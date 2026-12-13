import PL_Lean.PL10_IndRel

section Exercises


section Multiples_of_10
/-
Consider the set X defined by the following inference rules:

----- [R-ax]
X 10

X n   X m
---------- [R-add]
X (n + m)

X n   X m
---------- [R-Mul]
X (n * m)

We want to prove that all the elements of X are even.
-/

inductive X : Nat → Prop where
| ten : X 10
| add (n m : Nat) : X n → X m → X (n + m)
| mul (n m : Nat) : X n → X m → X (n * m)

/- __Exercise (difficulty: 1/4)__ Prove that 30 belongs to X -/

theorem X_thirty : X 30 := by
  sorry


def divides (d n : Nat) := ∃ k, n = d * k

/- __Exercise (difficulty: 3/4)__ Prove that every element in X is a multiple of 10.

Hint: by rule induction principle on the proof `hx`.
-/

theorem X_mul_10 {n : Nat} (hx : X n) : divides 10 n := by
  sorry


/- __Exercise (difficulty: 2/4)__ Prove that 42 does not belong to X

Hint: apply X_mul_10 to find a contradiction
-/

theorem not_X_fortytwo : ¬(X 42) := by
  sorry


end Multiples_of_10



section Subsequence

/-
## The subsequence relation

A list `xs` is a **subsequence** of `ys` when `xs` can be obtained from `ys` by deleting
zero or more elements, without changing the order of the remaining elements.

For example:

    [1, 3] is a subsequence of [1, 2, 3]

but:

    [3, 1] is not a subsequence of [1, 2, 3].

We define the relation using the following inference rules:

    ---------------- [S-Empty]
      Subseq [] ys

      Subseq xs ys
    ------------------------------ [S-Keep]
      Subseq (x :: xs) (x :: ys)

      Subseq xs ys
    ------------------------------ [S-Drop]
      Subseq xs (y :: ys)

The rule `S-Empty` says that the empty list is a subsequence of every list.

The rule `S-Keep` says that, if `xs` is a subsequence of `ys`, we can add
the same element to the beginning of both lists.

The rule `S-Drop` says that we may discard the first element of the larger list.
-/

inductive Subseq {A : Type} : List A → List A → Prop where
  | empty (ys : List A) :
      Subseq [] ys
  | keep {x : A} {xs ys : List A} :
      Subseq xs ys →
      Subseq (x :: xs) (x :: ys)
  | drop {y : A} {xs ys : List A} :
      Subseq xs ys →
      Subseq xs (y :: ys)


/-
### Building derivations

The following derivation proves that `[1, 3]` is a subsequence of `[1, 2, 3]`:

              ------------------------ [S-Empty]
                Subseq [] []
              ------------------------ [S-Keep]
                Subseq [3] [3]
              ------------------------ [S-Drop]
                Subseq [3] [2,3]
              ------------------------ [S-Keep]
                Subseq [1,3] [1,2,3]
-/

/-
__Exercise (difficulty: 1/4)__ Construct the derivation above.
-/

example : Subseq [1, 3] [1, 2, 3] := by
  sorry


/-
A judgment can have more than one derivation. For example, the following
two terms are both derivations of `Subseq [] [1]`.
-/

example : Subseq ([] : List Nat) [1] :=
  Subseq.empty [1]

example : Subseq ([] : List Nat) [1] :=
  Subseq.drop (Subseq.empty [])


/-
### Reflexivity

__Exercise (difficulty: 1/4)__ Prove that every list is a subsequence of itself.

This proof is by structural induction on `xs`, because no derivation is
given to us yet. We must construct one.
-/

theorem subseq_refl {A : Type} (xs : List A) : Subseq xs xs := by
  sorry


/-
### Inversion

__Exercise (difficulty: 1/4)__ Prove that the only list that can be a
subsequence of the empty list is the empty list.

Hint: perform inversion on the derivation `h`. Which rule could have produced
a judgment whose second list is empty?
-/

theorem subseq_empty_inv {A : Type} {xs : List A}
    (h : Subseq xs []) : xs = [] := by
  sorry


/-
As an immediate special case, a nonempty list cannot be a subsequence of the empty list.
-/

theorem cons_not_subseq_empty {A : Type} (x : A) (xs : List A) :
    ¬ Subseq (x :: xs) [] := by
  sorry


/-
### Subsequence and length

__Exercise (difficulty: 3/4)__ Prove that if `xs` is a subsequence of `ys`,
then `xs` cannot be longer than `ys`.

Hint: By rule induction on `h`. In the case `drop`, use `List.length_cons`.
-/

theorem subseq_length {A : Type} {xs ys : List A}
    (h : Subseq xs ys) : xs.length ≤ ys.length := by
  sorry


/-
__Exercise (difficulty: 3/4)__  Prove that the subsequence relation is not symmetric.
Deleting elements is possible, but it is not always possible to recover the deleted ones.

Hint: Give two concrete lists `xs` and `ys` such that `Subseq xs ys` holds but
`Subseq ys xs` does not. Then, use `subseq_length` to find a contradiction.
-/

theorem subseq_not_symmetric :
    ∃ xs ys : List Nat, Subseq xs ys ∧ ¬ Subseq ys xs := by
  sorry


/-
### Subsequence and membership

__Exercise (difficulty: 3/4)__ Prove that is `xs` is a subsequence of `ys`, then
every element of `xs` must also occur in `ys`.

Hint: by rule induction on `h`. Keep the element `x` and the hypothesis `x ∈ xs`
in the goal while performing the induction:

    induction h with ...

In the `keep` case, use `List.mem_cons` to distinguish whether the element is
the head of the list or belongs to its tail.
-/

theorem subseq_mem {A : Type} {xs ys : List A}
    (h : Subseq xs ys) :
    ∀ x, x ∈ xs → x ∈ ys := by
  sorry


/-
### Transitivity

If `xs` is a subsequence of `ys`, and `ys` is a subsequence of `zs`, then
`xs` is a subsequence of `zs`.

The proof illustrates once again the importance of keeping sufficiently
general information in the goal. We perform induction on the derivation of

    Subseq ys zs

and keep the first list `xs` and its derivation `Subseq xs ys` in the goal.
The induction hypothesis must work for every possible `xs`.

__Exercise (difficulty: 4/4)__ Prove transitivity of `Subseq`.

Hint: perform rule induction on `h2`.

* In the `empty` case, inversion on `h1` shows that `xs` must be empty.
* In the `keep` case, invert `h1`. Its last rule can be `empty`, `keep` or
  `drop`.
* In the `drop` case, apply the induction hypothesis and then `Subseq.drop`.
-/

theorem subseq_trans {A : Type} {ys zs : List A}
    (h2 : Subseq ys zs) :
    ∀ xs, Subseq xs ys → Subseq xs zs := by
  sorry

end Subsequence



section Big_step

/-
## Big-step semantics and its equivalence with `--->*`

The big-step semantics relates a term directly to its final value.  In the lecture:

      v is a value
    ---------------- [B-Value]
         v => v

      t0 => true      t1 => v
    ------------------------------- [B-IfTrue]
      if t0 then t1 else t2 => v

      t0 => false      t2 => v
    ------------------------------- [B-IfFalse]
      if t0 then t1 else t2 => v

In Lean, the three rules are three constructors.  The rule `B-Value` has a premise
`Value v`, because only the values evaluate to themselves.
-/

inductive BigStep : Term → Term → Prop where
  | B_Value {v : Term} :
      Value v → BigStep v v
  | B_IfTrue {t0 t1 t2 v : Term} :
      BigStep t0 Term.tru → BigStep t1 v → BigStep (Term.ite t0 t1 t2) v
  | B_IfFalse {t0 t1 t2 v : Term} :
      BigStep t0 Term.fls → BigStep t2 v → BigStep (Term.ite t0 t1 t2) v

/-
Here is the derivation of `t => true` (where `t` is `exT = if s then true else true`):
the guard `s = if true then false else false` evaluates to `false` by `B-IfTrue`, so the
conditional evaluates to the *second* branch, `true`, by `B-IfFalse`.

     ------------- [B-Value]  ------------- [B-Value]
      true => true             false => false
    ---------------------------------------- [B-IfTrue]      ------------- [B-Value]
     if true then false else false => false                    true => true
    --------------------------------------------------------------------------- [B-IfFalse]
                   if s then true else true => true
-/

theorem big_exT : BigStep exT Term.tru :=
  BigStep.B_IfFalse
    (BigStep.B_IfTrue (BigStep.B_Value Value.tru) (BigStep.B_Value Value.fls))
    (BigStep.B_Value Value.tru)

/-
__Exercise (difficulty: 1/4)__ Derive `if t then false else false => false`.
Hint: use `big_exT`.
-/

example : BigStep (Term.ite exT Term.fls Term.fls) Term.fls :=
  sorry


/-
### The two semantics agree

We prove that the two semantics agree: `t --->* v` if and only if `t => v`
(for a value `v`).  We prove the two directions.

#### From big-step to small-step

By rule induction on the derivation of `t => v`.  There is one case for each rule:

* `B-Value`: `v --->* v` by reflexivity;
* `B-IfTrue`: we have `t0 => true` and `t1 => v`, with the induction hypotheses
  `t0 --->* true` and `t1 --->* v`.  Then
  `if t0 then t1 else t2 --->* if true then t1 else t2 ---> t1 --->* v`: the first part
  uses the congruence lemma, then `E-IfTrue`, then the second induction hypothesis.
* `B-IfFalse`: similar.

__Exercise (difficulty: 3/4)__ Formalize this proof.  Hint: in the cases `B_IfTrue` and
`B_IfFalse` you obtain two induction hypotheses `ih0` and `ih1`.  Use
`star_ite_cond _ _ ih0` for the first part and `Star.trans` to concatenate it with
`Star.step Step.E_IfTrue ih1` (or `E_IfFalse`).
-/

theorem bigstep_to_star {t v : Term} (h : BigStep t v) : Star Step t v := by
  sorry


/-
#### From small-step to big-step

This direction needs a **lemma**: if `t ---> t'` and `t' => v`, then `t => v` (a small step
can be "added at the beginning" of a big-step derivation).  The proof is by induction on
the derivation of `t ---> t'`, and we keep `∀ v, ...` in the goal.

* `E-IfTrue`: `t = if true then t1 else t2` and `t' = t1`.  From `t1 => v` we get
  `if true then t1 else t2 => v` by `B-IfTrue`, using `true => true` (`B-Value`).
* `E-IfFalse`: similar.
* `E-If`: `t = if t0 then t1 else t2` and `t' = if t0' then t1 else t2`, with `t0 ---> t0'`
  and the induction hypothesis `ih : ∀ v, t0' => v → t0 => v`.  We have
  `if t0' then t1 else t2 => v`; by inversion, its last rule is `B-IfTrue` or `B-IfFalse`
  (not `B-Value`, since a conditional is not a value), and in both cases we use `ih` on the
  derivation of the guard.

__Exercise (difficulty: 3/4)__ Formalize this proof.  Hint: in the case `E_If`,
`intro v h` and then `cases h with`; there are three cases, `B_Value`, `B_IfTrue` and
`B_IfFalse`.  In the first one the hypothesis is `hv : Value (if t0' then t1 else t2)`:
`cases hv` closes it.  In the others, `ih _ h0` is a derivation of the guard of the
original term.
-/

theorem step_bigstep {t t' : Term} (hs : Step t t') :
    ∀ v, BigStep t' v → BigStep t v := by
  sorry


/-
__Exercise (difficulty: 2/4)__ Prove that if `t --->* v` and `v` is a value, then
`t => v`.  Hint: induction on the derivation of `Star Step t v`, with the hypothesis
`Value v` kept in the goal.  In the case `refl`, use `B-Value`; in the case `step`, use the
lemma `step_bigstep` with the induction hypothesis.
-/

theorem star_bigstep {t v : Term} (h : Star Step t v) : Value v → BigStep t v := by
  sorry


/-
The correspondence theorem of the lecture follows.
-/

theorem bigstep_iff_star {t v : Term} (hv : Value v) :
    BigStep t v ↔ Star Step t v :=
  ⟨bigstep_to_star, fun h => star_bigstep h hv⟩



/-
__Exercise (difficulty: 3/4)__ Prove that the big-step semantics is deterministic:
if `t => v1` and `t => v2` then `v1 = v2`.  Use the same technique as in
`step_deterministic`: induction on the first derivation, with `∀ v2` in the goal, and
inversion on the second derivation.

Hint: in the case `B_Value hv`, the second derivation can be `B_Value` (then `rfl`) or
`B_IfTrue` / `B_IfFalse`; in the last two cases the term would be both a value and a
conditional, and `cases hv` closes the goal.  In the case `B_IfTrue h0 h1 ih0 ih1`, if the
second derivation ends with `B_IfFalse h0' h2'`, then `ih0 _ h0' : true = false`, and
`cases` on this equation closes the goal (two different constructors).
-/

theorem bigstep_deterministic {t v1 : Term} (h1 : BigStep t v1) :
    ∀ v2, BigStep t v2 → v1 = v2 := by
  sorry

end Big_step


end Exercises
