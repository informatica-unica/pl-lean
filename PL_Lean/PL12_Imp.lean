set_option autoImplicit false

/-
# IMP: a simple imperative language

In the previous labs we studied languages of *expressions*. In this lab we move to an
*imperative* language, IMP, whose programs are *commands* that modify a **state**,
i.e. an assignment of values to variables.

The main focus will be on **formal verification**: translating an informal requirement into a
precise formal **specification**, and then formally verify that a given program satisties it.

The workflow will be:

1. understand what the program is expected to do;
2. identify its inputs, outputs, and assumptions;
3. write a precondition and a postcondition;
4. inspect the specification for missing, excessive, or vacuous requirements;
5. finally, prove that the implementation satisfies it.

GenAI tools can often automate Step 5.  They cannot decide whether Steps 1-4 correctly express
what we meant. A machine-checked proof of a bad specification is still a bad verification result.

By the end of the lab, you should be able to:

* read the syntax and semantics of a small imperative language;
* represent states as functions and understand state updates;
* read and build simple big-step evaluation derivations;
* explain the meaning of a Hoare triple and of partial correctness;
* translate informal requirements into preconditions and postconditions;
* use ghost variables to refer to values in the initial state;
* recognize specifications that are too weak, false, or vacuous;
* ask an automated tool for a proof without allowing it to change the statement.
-/


section Expressions

/-
## States


A **state** maps every program variable to a natural number. We represent it as a total function.
Thus `σ "x"` is the current value of the variable `x`.

Using a total function keeps the model simple: variables always have a value. A concrete initial
state may, for example, give value `0` to every variable that has not explicitly been initialized.
-/

abbrev Var := String
abbrev State := Var → Nat

/-
## Arithmetic and boolean expressions

IMP has two syntactic categories of expressions, which are evaluated in a state:

* **arithmetic expressions**, which denote natural numbers;
* **boolean expressions**, which denote booleans;

The syntax of arithmetic expressions is:

    a ::= n | x | a + a | a - a | a * a       (where n: Nat, x:Var)

and the syntax of Boolean expressions is

    b ::= true | false | a = a | a ≤ a | ¬b | b ∧ b | b ∨ b.

Note that boolean expressions contain arithmetic expressions, but not vice versa.
-/

inductive Aexp : Type where
  | val    : Nat → Aexp
  | var    : String → Aexp
  | add    : Aexp → Aexp → Aexp
  | sub    : Aexp → Aexp → Aexp
  | mul    : Aexp → Aexp → Aexp


/-
The syntax of boolean expressions is:

    b ::= true | false | a = a | a ≤ a | ¬b | b ∧ b | b ∨ b

Note that boolean expressions contain arithmetic expressions, but not vice versa.
-/

inductive Bexp : Type where
  | tru    : Bexp
  | fls    : Bexp
  | eq     : Aexp → Aexp → Bexp
  | leq    : Aexp → Aexp → Bexp
  | not    : Bexp → Bexp
  | and    : Bexp → Bexp → Bexp
  | or     : Bexp → Bexp → Bexp


/-
## Semantics of expressions

Expressions have no side effects, and their evaluation always terminates. We can then give
their semantics as recursive functions, by structural recursion on the expression.
The value of an expression depends on the state, which gives the values of variables.

    ⟦n⟧σ       = n
    ⟦x⟧σ       = σ(x)
    ⟦a1 + a2⟧σ = ⟦a1⟧σ + ⟦a2⟧σ      (and similarly for - and *)

Note that `-` is the subtraction on `Nat`, which is *truncated*: `3 - 5 = 0`.
-/

def eval_aexp (σ : State) (e : Aexp) : Nat := match e with
  | .val n      => n
  | .var x      => σ x
  | .add e1 e2  => (eval_aexp σ e1) + (eval_aexp σ e2)
  | .sub e1 e2  => (eval_aexp σ e1) - (eval_aexp σ e2)
  | .mul e1 e2  => (eval_aexp σ e1) * (eval_aexp σ e2)

/-
Boolean expressions evaluate to a `Bool`. Comparisons evaluate both sides with `eval_aexp`;
the logical connectives are interpreted by the corresponding operations on `Bool`.
-/

def eval_bexp (σ : State) (e : Bexp) : Bool := match e with
  | .tru        => true
  | .fls        => false
  | .eq e1 e2   => if (eval_aexp σ e1) = (eval_aexp σ e2) then true else false
  | .leq e1 e2  => if (eval_aexp σ e1) ≤ (eval_aexp σ e2) then true else false
  | .not e1     => not (eval_bexp σ e1)
  | .and e1 e2  => (eval_bexp σ e1) && (eval_bexp σ e2)
  | .or e1 e2   => (eval_bexp σ e1) || (eval_bexp σ e2)

/-
We fix a state σ₀ where x = 3, y = 5, and every other variable is 0.
-/

def σ₀ : State := fun v => if v = "x" then 3 else if v = "y" then 5 else 0


/-
__Exercise (difficulty: 1/4).__ Compute the value of `(x + 1) * y` in `σ₀` by hand, and then
ask Lean to check the result by computation.
-/

example : eval_aexp σ₀ (.mul (.add (.var "x") (.val 1)) (.var "y")) = 20 := by
  sorry


/-
__Exercise (difficulty: 1/4).__ Explain why `x - y ≤ 0` is true in `σ₀`, and then prove that
the expression `x - y ≤ 0 ∧ ¬(x = y)` evaluates to `true` in `σ₀`.
-/

example : eval_bexp σ₀ (.and (.leq (.sub (.var "x") (.var "y")) (.val 0))
                             (.not (.eq (.var "x") (.var "y")))) = true := by
  sorry

end Expressions



section Commands

/-
## Commands

The syntax of commands is:

    c ::= skip | x := a | c; c | if b then c else c | while b do c

We call the constructor for while loops `loop`, since `while` is a keyword in Lean.
-/

inductive Cmd : Type where
  | skip    : Cmd
  | assign  : Var → Aexp → Cmd
  | seq     : Cmd → Cmd → Cmd
  | ite     : Bexp → Cmd → Cmd → Cmd
  | loop    : Bexp → Cmd → Cmd


/-
## State update

The state `σ[x ↦ v]` maps `x` to `v` and every other variable `y` to its old value `σ y`.

    σ[x ↦ v](y) = v       if y = x
    σ[x ↦ v](y) = σ(y)    otherwise

The definition below is more general and updates any function. To test `x = a` in an `if`,
Lean needs to *decide* equality on `A`: this is required by the argument `[DecidableEq A]`.
Strings have decidable equality, so we can use `update` on states.
-/

def update {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : A → B :=
  fun x => if x = a then b else f x

/-
The two elementary properties of update are worth remembering:

* reading the variable just updated returns the new value;
* reading a different variable returns its old value.
-/

example (σ : State) (x : Var) (n : Nat) : update σ x n x = n := by
  simp [update]

example (σ : State) (x y : Var) (n : Nat) (h : y ≠ x) : update σ x n y = σ y := by
  simp [update, h]


/-
## Big-step semantics

We give the semantics of commands in **big-step** style: a judgement `⟨c, σ⟩ ⇓ σ'`
says that the command `c`, executed in the state `σ`, terminates in the state `σ'`.

Informally, such relation is defined by the following inference rules:

    ------------------ [C-Skip]        ---------------------------- [C-Assign]
      ⟨skip, σ⟩ ⇓ σ                      ⟨x := a, σ⟩ ⇓ σ[x ↦ ⟦a⟧σ]

      ⟨c1, σ⟩ ⇓ σ'    ⟨c2, σ'⟩ ⇓ σ''
    ---------------------------------- [C-Seq]
            ⟨c1; c2, σ⟩ ⇓ σ''

    ⟦b⟧σ = true    ⟨c1, σ⟩ ⇓ σ'                 ⟦b⟧σ = false    ⟨c2, σ⟩ ⇓ σ'
    ------------------------------ [C-IfTrue]   ------------------------------ [C-IfFalse]
    ⟨if b then c1 else c2, σ⟩ ⇓ σ'              ⟨if b then c1 else c2, σ⟩ ⇓ σ'

    ⟦b⟧σ = false                            ⟦b⟧σ = true    ⟨c; while b do c, σ⟩ ⇓ σ'
    ---------------------- [C-WhileFalse]   ---------------------------------------- [C-WhileTrue]
    ⟨while b do c, σ⟩ ⇓ σ                   ⟨while b do c, σ⟩ ⇓ σ'

Note that:

* there is one rule for each branch of the conditional, with the value of the guard
  as a premise (a constructor of an inductive predicate cannot "choose" with an `if`);
* the rule [C-WhileTrue] *unfolds* the loop: if the guard is true, executing
  `while b do c` is the same as executing `c; while b do c`.
  Its premise is about a command that is *larger* than the one in the conclusion!

The last point is why we define the semantics of commands as a *relation*, rather than as
a recursive function like `eval_aexp`: Lean only accepts functions that always terminate,
while a while loop may run forever. With a relation, a terminating execution corresponds
to a (finite) derivation, and a non-terminating one simply has no derivation.
-/

inductive Sem : Cmd → State → State → Prop where
  | C_Skip {σ : State} :
      Sem Cmd.skip σ σ
  | C_Assign {x : Var} {e : Aexp} {σ : State} :
      Sem (Cmd.assign x e) σ (update σ x (eval_aexp σ e))
  | C_Seq {c1 c2 : Cmd} {σ1 σ2 σ1': State} :
      Sem c1 σ1 σ1' →
      Sem c2 σ1' σ2 →
      Sem (Cmd.seq c1 c2) σ1 σ2
  | C_IfTrue {e : Bexp} {c1 c2 : Cmd} {σ1 σ2 : State} :
      eval_bexp σ1 e = true →
      Sem c1 σ1 σ2 →
      Sem (Cmd.ite e c1 c2) σ1 σ2
  | C_IfFalse {e : Bexp} {c1 c2 : Cmd} {σ1 σ2 : State} :
      eval_bexp σ1 e = false →
      Sem c2 σ1 σ2 →
      Sem (Cmd.ite e c1 c2) σ1 σ2
  | C_WhileFalse {e : Bexp} {c : Cmd} {σ1 : State} :
      eval_bexp σ1 e = false →
      Sem (Cmd.loop e c) σ1 σ1
  | C_WhileTrue {e : Bexp} {c : Cmd} {σ1 σ2 : State} :
      eval_bexp σ1 e = true →
      Sem (Cmd.seq c (Cmd.loop e c)) σ1 σ2 →
      Sem (Cmd.loop e c) σ1 σ2


/-
### Derivations

To prove `Sem c σ σ'` we build a derivation: `apply` a rule, and then prove its premises.
The premises about guards, such as `eval_bexp σ b = true`, are closed by `rfl`,
since `eval_bexp` computes.

Note that in the statements we write the final state as a sequence of updates of the
initial one, e.g. `update (update σz "x" 3) "y" 5`. This is exactly the state that the
rule [C-Assign] produces, so `exact Sem.C_Assign` works without further computation.

We use the state σz for the state in which every variable is 0.
-/

def σz : State := fun _ => 0

/-
__Exercise (difficulty: 1/4)__  Build the derivation for

    x := 3; y := x + 2
-/

example :
    Sem (.seq (.assign "x" (.val 3)) (.assign "y" (.add (.var "x") (.val 2))))
        σz (update (update σz "x" 3) "y" 5) := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Build the derivation for

    if x = 0 then y := 1 else y := 2

Hint: first decide which of the two rules for the conditional applies.
-/

example :
    Sem (.ite (.eq (.var "x") (.val 0)) (.assign "y" (.val 1)) (.assign "y" (.val 2)))
        σz (update σz "y" 1) := by
  sorry

/-
__Exercise (difficulty: 2/4)__ Build the derivation for

    while x ≤ 1 do x := x + 1

Hint: how many iterations does the loop make? Draw the derivation tree before writing the proof.
-/

example : Sem (.loop (.leq (.var "x") (.val 1)) (.assign "x" (.add (.var "x") (.val 1))))
          σz (update (update σz "x" 1) "x" 2) := by
  sorry

end Commands



section Hoare_triples

/-
# Specifications and Hoare triples

An **assertion** is a property of a state. For example,

    fun σ => σ "x" ≤ σ "y"

is the assertion that the current value of `x` does not exceed the current value of `y`.
Assertions return `Prop`, not `Bool`: they are logical statements to be proved,
rather than Boolean expressions executed by an IMP program.
-/

abbrev Assn := State → Prop

/-
A **Hoare triple** `{P} c {Q}` expresses **partial correctness**:

* execution starts in a state satisfying the **precondition** `P`;
* if `c` terminates in a final state;
* then that final state satisfies the **postcondition** `Q`.

Note that such a specification does not assert that `c` terminates.
Termination and total correctness will be discussed later.
-/

def Hoare (P : Assn) (c : Cmd) (Q : Assn) : Prop :=
  ∀ σ σ', P σ → Sem c σ σ' → Q σ'

notation:25 "{" P "} " c:max " {" Q "}" => Hoare P c Q

/-
In the notation `{P} c {Q}`, a command that is not just a name must be written between
parentheses, e.g. `{P} (Cmd.seq c1 c2) {Q}`. Otherwise, Lean would read `{Q}` as one
more argument of `Cmd.seq`.

Note that the triple says nothing about executions that *do not terminate*: if `c`
does not terminate from σ, then there is no σ' such that `⟨c, σ⟩ ⇓ σ'`, and the triple
holds trivially. For this reason, `{P} c {Q}` is said to express **partial correctness**:
*if* the program terminates, *then* its result is correct.
-/


/-
## First example: increment

Consider the following command that increases a variable `x`:
-/

def incr : Cmd :=
  .assign "x" (.add (.var "x") (.val 1))

/-
An informal specification is the following:

    If `x` initially contains `n`, after `x := x + 1` it contains `n + 1`.

We translate it into the following pre- and post-conditions:
- **pre**: `x` is `n` before the execution;
- **post**: `x` is `n + 1` after.

Note that the specification needs a name, `n`, for the *initial* value of `x`.
It is not a variable of the program, but is used only in the specification: we call it
a **ghost variable**. In Lean, it is simply a parameter of the theorem.
-/


def incr_spec (n : Nat) : Prop :=
  {fun σ => σ "x" = n}        -- precondition
    incr
  {fun σ => σ "x" = n + 1}    -- postcondition

/-
The theorem `incr_correct` states that the program `incr` satisfies the specification.
The proof is straightforward: unfold the definitions, introduce the initial and final states,
and invert the semantic derivation.
-/

theorem incr_correct (n : Nat) : incr_spec n := by
  unfold incr_spec incr
  intro σ σ' hp hs
  cases hs
  simp [update, eval_aexp, hp]


/-
## Checking unaffected variables

Sometimes we want to specify not only the result but also that every unrelated
variable is preserved.  A ghost variable may be an entire state.

The program below copies `x` into `y`.  Its strong specification says both that the
copy succeeds and that every variable other than `y` retains its initial value.
-/

def copyXtoY : Cmd :=
  .assign "y" (.var "x")

def copyXtoY_spec : Prop :=
  ∀ init : State,
    {fun σ => σ = init}
      copyXtoY
    {fun σ => σ "y" = init "x" ∧
              ∀ z : Var, z ≠ "y" → σ z = init z}

theorem copyXtoY_correct : copyXtoY_spec := by
  sorry

/-
__Exercise (difficulty: 1/4, specification only)__ Write a weaker contract that states
only that the final value of `y` equals to the initial value of `x`. Compare it with
`copyXtoY_spec`: which accidental changes would the weaker contract fail to detect?
-/


/-
## Multiple assignments

The program

    y := x + x;
    x := y + 1

should finish with `y = 2n` and `x = 2n + 1` when the initial value of `x` is `n`.

__Exercise (difficulty: 1/4)__ First check that the specification below says exactly that.
Only afterwards complete its proof.
-/

def double_incr : Cmd :=
  .seq (.assign "y" (.add (.var "x") (.var "x")))
       (.assign "x" (.add (.var "y") (.val 1)))

def double_incr_spec : Prop :=
  ∀ n : Nat,
    {fun σ => σ "x" = n}
      double_incr
    {fun σ => σ "x" = 2 * n + 1 ∧ σ "y" = 2 * n}

theorem double_incr_correct : double_incr_spec := by
  sorry


/-
## Swapping two variables

Informal requirement:

  Exchange the values of `x` and `y`.

Two ghost variables are needed, one for each initial value.

__Exercise (difficulty: 2/4)__ Complete `swap_spec` before looking at, or generating, the proof.
Do not put an unnecessary assumption in the precondition.
-/

/- Here is a program that swaps `x` with `y`:

    z := x; x := y; y := z
-/

def swap : Cmd :=
  .seq (.assign "z" (.var "x"))
       (.seq (.assign "x" (.var "y"))
             (.assign "y" (.var "z")))

def swap_spec : Prop :=
  sorry


/-
__Exercise (difficulty: 2/4)__ Prove that the `swap` program respects the specification.

Hint: the derivation of `Sem (c1; c2) σ σ'` ends with [C-Seq]: use `cases hs with`
and name the two premises.
-/

theorem swap_correct : swap_spec := by
  sorry

/-
## Maximum

The following program stores the maximum of the initial values of `x` and `y` in `m`.

    if x ≤ y then m := y else m := x
-/

def max2 : Cmd :=
  .ite (.leq (.var "x") (.var "y"))
       (.assign "m" (.var "y"))
       (.assign "m" (.var "x"))

/-
__Exercise (difficulty: 2/4)__ Complete the specification of `max2` using ghost variables `x0` and `y0`.

Note that a weak postcondition such as `x ≤ m ∧ y ≤ m` is insufficient: it would also accept
an implementation that always returns a large number.
-/

def max2_spec (x0 y0 : Nat) : Prop :=
  sorry

/-
__Exercise (difficulty: 3/4)__ Now prove that `max2` respects the specification.

Hint: for the if-then-else, you need to consider two cases, `C_IfTrue` and `C_IfFalse`.
Use `omega` to close after simplifications.
-/

theorem max2_correct (x0 y0 : Nat) : max2_spec x0 y0 := by
  sorry

/-
## Distance

The program below computes the distance between the initial values of `x` and `y`.
Note that the program does not merely write `d = x - y ∨ d = y - x`: because subtraction
on `Nat` is truncated, that formula is easy to satisfy with `d = 0` in the wrong branch.

    if x ≤ y then d := y - x else d := x - y

The distance has the following property: adding it to the smaller input gives the larger input.
-/

def dist : Cmd :=
  .ite (.leq (.var "x") (.var "y"))
       (.assign "d" (.sub (.var "y") (.var "x")))
       (.assign "d" (.sub (.var "x") (.var "y")))

/-
__Exercise (difficulty: 2/4)__ Complete the specification and then prove it.
Use ghost variables so that the result refers unambiguously to the initial inputs.
-/

def dist_spec (x0 y0 : Nat) : Prop :=
  sorry

theorem dist_correct (x0 y0 : Nat) : dist_spec x0 y0 := by
  sorry

end Hoare_triples



/-
## Neuro-symbolic verification: Lean + GenAI

Writing proofs by hand is tedious, and for larger programs it quickly becomes impractical.
We can combine GenAI tools with Lean, using the following workflow:

* the human writes the formal specification;
* an AI tool generates a proof of the fixed theorem statement;
* Lean checks the proof.

A useful prompt to the AI is:

> Prove the theorem below without changing its statement or any definition.
> Use Lean 4 without Mathlib, using the tactics studied in the course.
> Do not leave any `sorry`, and do not add axioms.

After receiving a proof:

1. check that the theorem statement, and the definitions it uses, have not been changed;
2. check that the file compiles without errors;
3. run `#print axioms` on the theorem: it must list only Lean's standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`), and in particular not `sorryAx`.

Be aware that the proof certifies only the formal specification: it does not certify
that the specification captures the intended requirements.
-/


section Writing_specifications

/-
In the rest of the lecture we focus on specifications. Write the contract before asking
for any proof. For each one, also give one example of an incorrect implementation that
your postcondition rejects.

Each exercise follows the workflow described above:

1. complete the definition `prog_spec`: this is *your* part, and no AI should be used here;
2. the theorem `prog_correct : prog_spec` is left with a `sorry`: ask an AI tool to
   replace it with a proof, using the prompt above, and paste the proof in this file;
3. check the output of `#print axioms prog_correct`, which follows each theorem:
   while the proof is incomplete, it mentions `sorryAx`.

The programs with loops are harder to prove: in this file we have no proof rules for
loops, so the proof must reason directly on the derivations of `Sem`. If the AI gets
stuck, suggest it the *invariant* of the loop: a property of the variables that holds
before the loop, and after each iteration.
-/


/-
__Exercise: specification review (difficulty: 3/4)__ For each statement below, decide whether it is:

* false;
* true but too weak;
* true only vacuously;
* a useful specification.

Justify the answer without proving the triple.

1. `{True} x := 0 {True}`
2. `{False} x := 0 {x = 1}`
3. `{x = n} x := x + 1 {x > 0}`
4. `{x = n} x := x + 1 {x = n + 1}`
5. `{x = n} while true do skip {x = n}`

Remember that our triples express partial correctness: Item 5 says nothing about termination.
-/


/-
__Exercise: comparison flag (difficulty: 1/4)__ The following program sets the flag `r` to `1` if
`x ≤ y`, and to `0` otherwise:

    if x ≤ y then r := 1 else r := 0

Write a specification that relates the final value of `r` to the initial values of `x` and `y`.
Make sure that your postcondition rejects an implementation that sets `r` to a value other than `0` or `1`.
-/

def compareXY : Cmd :=
  .ite (.leq (.var "x") (.var "y"))
       (.assign "r" (.val 1))
       (.assign "r" (.val 0))

def compareXY_spec (x0 y0 : Nat) : Prop :=
  sorry

theorem compareXY_correct (x0 y0 : Nat) : compareXY_spec x0 y0 := by
  sorry

#print axioms compareXY_correct


/-
__Exercise: a stronger swap contract (difficulty: 2/4)__ Strengthen `swap_spec` so that it
additionally requires every variable other than `x`, `y`, and the temporary `z` to retain its
initial value. Use a ghost variable `initial : State`.

Before asking for a proof, compare it with `swap_spec` and decide which is the more
appropriate public interface for `swap`.
-/

def swap_strong_spec : Prop :=
  sorry

theorem swap_strong_correct : swap_strong_spec := by
  sorry

#print axioms swap_strong_correct


/-
__Exercise: safe decrement (difficulty: 2/4)__ The following program decrements `x` unless it is
already zero.  Write a specification that relates the final value to a ghost variable
`n` containing the initial value. Avoid a postcondition that merely repeats the code.

Hint: distinguish `n = 0` from `n > 0`, or characterize the result using addition.
-/

def safeDecr : Cmd :=
  .ite (.eq (.var "x") (.val 0))
       .skip
       (.assign "x" (.sub (.var "x") (.val 1)))

def safeDecr_spec : Prop :=
  sorry

theorem safeDecr_correct : safeDecr_spec := by
  sorry

#print axioms safeDecr_correct


/-
__Exercise: countdown (difficulty: 2/4)__ Write a specification for the following countdown loop:

> If `x` initially contains `n`, then, whenever the loop terminates, `x` is zero.

Notice that this is a partial correctness, as the contract does not itself claim that the loop terminates.
-/

def countdown : Cmd :=
  .loop (.not (.eq (.var "x") (.val 0)))
        (.assign "x" (.sub (.var "x") (.val 1)))

def countdown_spec : Prop :=
  sorry

theorem countdown_correct : countdown_spec := by
  sorry

#print axioms countdown_correct


/-
__Exercise: multiplication (difficulty: 3/4)__ The following program is intended to multiply the
initial values of `x` and `n` by repeated addition. It uses `r` as an accumulator and consumes `n`.

  r := 0;
  while (n ≠ 0) {
    r := r + x;
    n := n - 1;
  }

Write a contract stating that the final value of `r` is the product of the two initial inputs.
Decide explicitly whether the contract should also require `x` to be preserved and `n` to become 0.
-/

def multiply : Cmd :=
  .seq (.assign "r" (.val 0))
       (.loop (.not (.eq (.var "n") (.val 0)))
         (.seq (.assign "r" (.add (.var "r") (.var "x")))
               (.assign "n" (.sub (.var "n") (.val 1)))))

def multiply_spec : Prop :=
  sorry

theorem multiply_correct : multiply_spec := by
  sorry

#print axioms multiply_correct



/-
__Exercise: sorting two variables (difficulty: 2/4)__ The following program sorts the
values of `x` and `y`, using the program `swap` defined above:

    if x ≤ y then skip else swap

Write a specification stating that, at the end, `x` and `y` contain their initial values
in increasing order. Note that the postcondition `x ≤ y` alone is too weak: it is also
met by `x := 0; y := 0`.
-/

def sort2 : Cmd :=
  .ite (.leq (.var "x") (.var "y")) .skip swap

def sort2_spec : Prop :=
  sorry

theorem sort2_correct : sort2_spec := by
  sorry

#print axioms sort2_correct


/-
__Exercise: parity (difficulty: 2/4)__ The following program computes the parity of `x`,
by repeatedly subtracting 2:

    while 2 ≤ x do x := x - 2

Write a specification relating the final value of `x` to its initial value `n`.
Is the postcondition `x < 2` enough? If not, give an incorrect implementation that satisfies it.
-/

def parity : Cmd :=
  .loop (.leq (.val 2) (.var "x")) (.assign "x" (.sub (.var "x") (.val 2)))

def parity_spec : Prop :=
  sorry

theorem parity_correct : parity_spec := by
  sorry

#print axioms parity_correct


/-
__Exercise: integer division (difficulty: 3/4)__ The following program divides `x` by `y`,
by repeated subtraction: at the end, `q` should be the quotient and `r` the remainder.

    q := 0; r := x; while y ≤ r do (r := r - y; q := q + 1)

Write a specification, without using `/` and `%`: describe the quotient and the remainder
by their properties.

Then answer this question: does your precondition need to require `y > 0`?
Hint: what happens when `y = 0`? Recall that our triples express partial correctness.
-/

def divide : Cmd :=
  .seq (.assign "q" (.val 0)) (.seq (.assign "r" (.var "x"))
    (.loop (.leq (.var "y") (.var "r"))
      (.seq (.assign "r" (.sub (.var "r") (.var "y")))
            (.assign "q" (.add (.var "q") (.val 1))))))

def divide_spec : Prop :=
  sorry

theorem divide_correct : divide_spec := by
  sorry

#print axioms divide_correct


/-
__Exercise: when the proof fails (difficulty: 2/4)__ If the AI cannot prove a triple, the
reason may be that the triple is *false*: the program has a bug, or the specification
is wrong. In this case, we can prove the *negation* of the triple, by exhibiting a
concrete execution that violates the postcondition.

The following program is meant to compute the maximum of `x` and `y`, but it has a bug:

    if x ≤ y then m := x else m := y

Prove that it does not meet the specification of the maximum.

Hint: choose an initial state `σ1`, build the derivation `Sem maxBuggy σ1 σ1'` with the
rules of `Sem`, and apply the triple to it. Note that the triple is written between
parentheses after `¬`: otherwise, Lean would read `¬ {fun _ => True}` as the negation
of a set.
-/

def maxBuggy : Cmd :=
  .ite (.leq (.var "x") (.var "y")) (.assign "m" (.var "x")) (.assign "m" (.var "y"))

theorem maxBuggy_wrong :
    ¬ ({fun _ => True} maxBuggy {fun σ => σ "x" ≤ σ "m" ∧ σ "y" ≤ σ "m"}) := by
  sorry



/-
## Looking ahead: Hoare rules

So far, we have proved Hoare triples directly from their definition: we unfolded
`Hoare`, and inverted the whole derivation of the execution. This works well for short
programs without loops, but it does not scale: the proof follows the execution step by
step, and for a loop we do not even know in advance how many iterations it makes.

The usual approach is based on the **Hoare rules**: one rule for each command (skip,
assignment, sequence, conditional, while), which lets us build the proof of a triple
compositionally, following the structure of the program rather than its execution.

Crucially, the rule for while loops relies on an **invariant**: an assertion that holds
before the loop, and is preserved by every iteration.
-/

end Writing_specifications
