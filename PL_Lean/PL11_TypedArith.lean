set_option autoImplicit false

/-
# Typed arithmetic expressions

In the previous lab we formalized the semantics of a language of boolean expressions,
and we observed that, in that language, *every normal form is a value*.

In this lab we extend the language with natural numbers (`0`, `succ`, `pred`, `iszero`).
Then something new happens: there are terms that cannot make a step, but are not values,
such as `if 0 then true else false`. These terms are **stuck**: they are the formal
counterpart of a program that "goes wrong" at run time.

A **type system** is a static discipline that rules out stuck terms. We will formalize:

* the syntax, the values and the small-step semantics of the language;
* the **typing relation**, as an inductive predicate `Typing t T`;
* the two theorems that, together, give **type safety**:

      progress:       a well-typed term is a value, or it makes a step;
      preservation:   if a well-typed term makes a step, the result has the same type.

By the end of the lab, you should be able to:

* write the typing rules of a simple language as an `inductive` definition;
* build typing derivations, and use `cases` to *invert* them;
* prove the **canonical forms** lemmas, which say what a value of a given type looks like;
* prove **progress** and **preservation**, and combine them into **type safety**;
-/


section Syntax

/-
## Syntax and values

We consider the language of **arithmetic expressions**:

    t ::= true | false | if t then t else t | 0 | succ t | pred t | iszero t  (terms)
    nv ::= 0 | succ nv                                                        (numeric values)
    v  ::= true | false | nv                                                  (values)

As in the previous lab, we formalize terms are an **inductive type**, and values as an
**inductive predicate** on terms.
-/

inductive Term : Type where
  | tru    : Term
  | fls    : Term
  | ite    : Term → Term → Term → Term
  | zero   : Term
  | succ   : Term → Term
  | pred   : Term → Term
  | iszero : Term → Term

/-
Numeric values are defined by two rules, which say that `0` is a numeric value,
and that `succ nv` is a numeric value when `nv` is:

                                      NumValue t
    ---------------- [NV-Zero]      ------------------- [NV-Succ]
      NumValue 0                      NumValue (succ t)

Values are the booleans `true` and `false`, and the numeric values.
-/

inductive NumValue : Term → Prop where
  | zero : NumValue .zero
  | succ {t : Term} : NumValue t → NumValue (t.succ)

inductive Value : Term → Prop where
  | tru : Value .tru
  | fls : Value .fls
  | num {t : Term} : NumValue t → Value t

/-
We define three terms to use in examples.
-/

abbrev n1 : Term := Term.succ Term.zero                        -- succ 0
abbrev n2 : Term := Term.succ (Term.succ Term.zero)            -- succ (succ 0)
abbrev n3 : Term := Term.succ (Term.succ (Term.succ Term.zero))

example : NumValue n2 := NumValue.succ (NumValue.succ NumValue.zero)


/-
__Exercise (difficulty: 1/4)__ Derive `Value n3`.
-/

example : Value n3 := by
  sorry


/-
__Exercise (difficulty: 2/4)__ The term `succ true` is not a value, because `true` is not
a numeric value.

Hint: `case` analysis on the premises until you find a contradiction.
-/

theorem succ_tru_not_value : ¬ Value (Term.succ Term.tru) := by
  sorry

end Syntax



section Semantics

/-
## Small-step semantics

The evaluation relation extends the one of the previous lab with rules for the numbers.

    ------------------------------------  [E-IfTrue]
      if true then t1 else t2 ---> t1

    ------------------------------------  [E-IfFalse]
      if false then t1 else t2 ---> t2

                    t0 ---> t0'
    -----------------------------------------------------  [E-If]
      if t0 then t1 else t2 ---> if t0' then t1 else t2

          t ---> t'                                t ---> t'
    ---------------------  [E-Succ]        ---------------------  [E-Pred]
     succ t ---> succ t'                    pred t ---> pred t'

                                              NumValue nv
    -------------------  [E-PredZero]    -------------------------  [E-PredSucc]
      pred 0 ---> 0                        pred (succ nv) ---> nv

            t ---> t'
    -------------------------------  [E-IsZero]
      iszero t ---> iszero t'

    ----------------------------  [E-IsZeroZero]
      iszero 0 ---> true

      NumValue nv
    -----------------------------------  [E-IsZeroSucc]
      iszero (succ nv) ---> false

Observe that the rules `E-PredSucc` and `E-IsZeroSucc` have a premise that is *not* a
transition: `nv` must be a numeric value. This is needed to make the evaluation of
`pred (succ t)` *deterministic*: the argument of `succ` must be evaluated until it is
a numeric value, before `pred` can remove the `succ`.
-/

inductive Step : Term → Term → Prop where
  | E_IfTrue  {t1 t2 : Term} :
      Step (Term.ite Term.tru t1 t2) t1
  | E_IfFalse {t1 t2 : Term} :
      Step (Term.ite Term.fls t1 t2) t2
  | E_If {t0 t0' t1 t2 : Term} :
      Step t0 t0' →
      Step (Term.ite t0 t1 t2) (Term.ite t0' t1 t2)
  | E_Succ {t t' : Term} :
      Step t t' →
      Step (Term.succ t) (Term.succ t')
  | E_PredZero :
      Step (Term.pred Term.zero) Term.zero
  | E_PredSucc {t : Term} :
      NumValue t →
      Step (Term.pred (Term.succ t)) t
  | E_Pred {t t' : Term} :
      Step t t' →
      Step (Term.pred t) (Term.pred t')
  | E_IsZeroZero :
      Step (Term.iszero Term.zero) Term.tru
  | E_IsZeroSucc {t : Term} :
      NumValue t →
      Step (Term.iszero (Term.succ t)) Term.fls
  | E_IsZero {t t' : Term} :
      Step t t' →
      Step (Term.iszero t) (Term.iszero t')


example : Step (Term.pred n1) Term.zero := by
  apply Step.E_PredSucc
  apply NumValue.zero


/- __Exercise (difficulty: 1/4)__ Prove that:

    pred (succ (pred 0)) ---> pred (succ 0) ---> 0
-/

example : Step (Term.zero.pred.succ.pred) Term.zero.succ.pred := by
  sorry


/-
The multi-step relation `--->*` is the reflexive and transitive closure of `--->`,
defined as in the previous lab.
-/

inductive Star {A : Type} (R : A → A → Prop) : A → A → Prop where
  | refl {a : A} : Star R a a
  | step {a b c : A} : R a b → Star R b c → Star R a c

/-
__Exercise (difficulty: 1/4)__ Prove that:

    iszero (pred (succ 0))
    ---> iszero 0              by E-IsZero (E-PredSucc NV-Zero)
    ---> true                  by E-IsZeroZero
-/

example : Star Step (Term.iszero (Term.pred n1)) Term.tru := by
  sorry


/- __Exercise (difficulty: 1/4)__ Prove that:

  if iszero (pred (succ 0)) then succ 0 else 0 --->* succ 0
-/

example : Star Step
    (Term.ite (Term.iszero (Term.pred n1)) n1 Term.zero) n1 := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Prove that:

  pred (succ (succ 0)) --->* succ 0
-/

example : Star Step (Term.pred n2) n1 := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Prove that:

  succ (pred (succ 0)) --->* succ 0
-/

example : Star Step (Term.succ (Term.pred n1)) n1 := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Prove that:

  if iszero (succ 0) then 0 else succ 0 --->* succ 0
-/

example : Star Step
    (Term.ite (Term.iszero n1) Term.zero n1) n1 := by
  sorry

end Semantics



section Normal_forms

/-
## Normal forms and stuck terms

A term is a **normal form** if no step is possible from it.

In the language of booleans, the normal forms were exactly the values. This is not true
here: a normal form that is *not* a value is called a **stuck term**.
-/

def NormalForm (t : Term) : Prop := ∀ t', ¬ Step t t'

def Stuck (t : Term) : Prop := NormalForm t ∧ ¬ Value t

/-
For example, we prove below that `if 0 then true else false` is stuck:
* no rule applies: `E-IfTrue` and `E-IfFalse` need a guard that is `true` or `false`, and
  `E-If` needs the guard `0` to make a step, but no rule applies to `0`;
* it is not a value.
-/

theorem stuck_ite_zero : Stuck (Term.ite Term.zero Term.tru Term.fls) := by
  unfold Stuck
  constructor
  . unfold NormalForm
    intro t'
    intro hs
    cases hs with
    | E_If hif =>
      cases hif
  . intro hv
    cases hv with
    | num hnv =>
      cases hnv


/-
Stuck terms are what the type system should rule out: they correspond to run-time errors,
such as calling `pred` on a boolean.
-/

/-
__Exercise (difficulty: 1/4)__ Prove that `pred true` is stuck.
-/

theorem stuck_pred_tru : Stuck (Term.pred Term.tru) := by
  sorry


/-
__Exercise (difficulty: 2/4)__ Prove that `succ true` is stuck.

Hint: for the second component, you have already proved a theorem.
-/

theorem stuck_succ_tru : Stuck (Term.succ Term.tru) := by
  sorry


/-
### Values are normal forms

This holds in the new language too, but the proof for numeric values needs an induction
on the derivation of `NumValue t`: `succ nv` can only make a step if `nv` can, and a
numeric value is a normal form by the induction hypothesis.
-/

/-
__Exercise (difficulty: 2/4)__ Prove that a numeric value is a normal form.

Hint: by rule induction on the derivation of `NumValue t`. For `succ`, the only rule
for a step from `succ t` is `E-Succ`.
-/

theorem numvalue_is_normal {t : Term} (hnv : NumValue t) : NormalForm t := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Prove that a value is a normal form.
-/

theorem value_is_normal {t : Term} (hv : Value t) : NormalForm t := by
  sorry

end Normal_forms



section Typing

/-
## Types and the typing relation

The language has two types:

    T ::= Bool | Nat
-/

inductive Ty : Type where
  | bool : Ty
  | nat  : Ty

/-
The **typing relation** `⊢ t : T` says that the term `t` has type `T`.
It is defined by the following rules, one for each form of term:

    ------------- [T-True]    -------------- [T-False]    --------- [T-Zero]
    ⊢ true : Bool             ⊢ false : Bool              ⊢ 0 : Nat

    ⊢ t0 : Bool      ⊢ t1 : T      ⊢ t2 : T
    ---------------------------------------- [T-If]
            ⊢ if t0 then t1 else t2 : T

    ⊢ t : Nat                 ⊢ t : Nat                 ⊢ t : Nat
    -------------- [T-Succ]   -------------- [T-Pred]   -----------------  [T-IsZero]
    ⊢ succ t : Nat            ⊢ pred t : Nat            ⊢ iszero t : Bool

Observe that:
* the type of a term depends only on the types of its subterms, so the typing relation is
  *syntax-directed*: for each form of term there is exactly one rule;
* in `T-If` the two branches must have the *same* type `T`, which is the type of the
  whole conditional.

As for `Step`, in Lean the typing relation is an inductive predicate with a constructor
for each rule. Its two arguments are a term and a type.
-/

inductive Typing : Term → Ty → Prop where
  | T_True  : Typing Term.tru Ty.bool
  | T_False : Typing Term.fls Ty.bool
  | T_If {t0 t1 t2 : Term} {T : Ty} :
      Typing t0 Ty.bool →
      Typing t1 T →
      Typing t2 T →
      Typing (Term.ite t0 t1 t2) T
  | T_Zero : Typing Term.zero Ty.nat
  | T_Succ {t : Term} :
      Typing t Ty.nat →
      Typing (Term.succ t) Ty.nat
  | T_Pred {t : Term} :
      Typing t Ty.nat →
      Typing (Term.pred t) Ty.nat
  | T_IsZero {t : Term} :
      Typing t Ty.nat →
      Typing (Term.iszero t) Ty.bool

/-
We introduce the textbook notation `⊢ t : T` for `Typing t T` (type `\vdash` for `⊢`).
-/

notation:40 "⊢ " t " : " T => Typing t T


example : ⊢ Term.zero : Ty.nat := by
  apply Typing.T_Zero


/-
A **typing derivation** is a term of type `Typing t T`. For example, the term

    if iszero 0 then succ 0 else 0

  has type `Nat`:

    (1)  ⊢ 0 : Nat                                  [T-Zero]
    (2)  ⊢ iszero 0 : Bool                          [T-IsZero], from (1)
    (3)  ⊢ succ 0 : Nat                             [T-Succ], from (1)
    (4)  ⊢ if iszero 0 then succ 0 else 0 : Nat     [T-If], from (2), (3) and (1)
-/

example : ⊢ (Term.ite (Term.iszero Term.zero) n1 Term.zero) : Ty.nat := by
  apply Typing.T_If
  . apply Typing.T_IsZero
    apply Typing.T_Zero
  . unfold n1
    apply Typing.T_Succ
    apply Typing.T_Zero
  . apply Typing.T_Zero


/-
__Exercise (difficulty: 1/4)__ Derive:

    ⊢ iszero (pred (succ 0)) : Bool
-/

example : ⊢ (Term.iszero (Term.pred n1)) : Ty.bool := by
  sorry

/-
__Exercise (difficulty: 1/4)__ Derive:

    ⊢ if true then (if false then 0 else succ 0) else pred 0 : Nat
-/

example :
  ⊢ (Term.ite Term.tru (Term.ite Term.fls Term.zero n1) (Term.pred Term.zero)) : Ty.nat := by
  sorry


/-
### Ill-typed terms

We prove that there is no derivation of `⊢ if 0 then true else false : T`, for any `T`.
We reason by **inversion**, analysing which rules could be used to deduce the last rule
of a derivation. Since the term is a conditional, it can only be `T-If`; but its premise
`⊢ 0 : Bool` is not derivable, because the only rule for `0` is `T-Zero`, whose conclusion
is `⊢ 0 : Nat`.
-/

theorem ite_zero_untypable : ¬ ∃ T, ⊢ (Term.ite Term.zero Term.tru Term.fls) : T := by
  intro h
  rcases h with ⟨T,hT⟩
  cases hT with
  | T_If hT0 _ _ =>
    cases hT0       -- h0 : ⊢ 0 : Bool; no rule applies


/-
__Exercise (difficulty: 1/4)__ Prove that `succ true` is not typable.
-/

theorem succ_tru_untypable : ¬ ∃ T, ⊢ (Term.succ Term.tru) : T := by
  sorry


/-
__Exercise (difficulty: 2/4)__ Prove that `if true then 0 else false` is not typable.
-/

theorem ite_branches_differ :
    ¬ ∃ T, Typing (Term.ite Term.tru Term.zero Term.fls) T := by
  sorry


/-
### Inversion lemmas

The use of `cases` on a typing derivation is called *inversion of the typing relation*:
it tells us, for a term of a given form, what the premises of the last rule must be.
We state two of these results as lemmas.

For `succ t` we learn that the type is `Nat` and that `t` has type `Nat`.
-/

theorem succ_inv {t : Term} {T : Ty} (h : ⊢ Term.succ t : T) :
    T = Ty.nat  ∧  ⊢ t : Ty.nat := by
  cases h with
  | T_Succ h1 => exact ⟨rfl, h1⟩


/-
__Exercise (difficulty: 1/4)__ Inversion for the conditional.
-/

theorem ite_inv {t0 t1 t2 : Term} {T : Ty} (h : ⊢ Term.ite t0 t1 t2 : T) :
    (⊢ t0 : Ty.bool)  ∧  (⊢ t1 : T)  ∧  (⊢ t2 : T) := by
  sorry


/-
### Uniqueness of types

Each term has *at most one* type. As for the determinism of `--->` in the previous lab,
we state the theorem with the quantifier on the second derivation inside the goal,
and we do the induction on the first derivation.
-/

/-
__Exercise (difficulty: 3/4)__ Prove that the type of a term, if any, is unique.

Hint: by induction on the first derivation. In each case, use `cases` on the second one.
For `T-If`, the induction hypothesis about the branch `t1` gives the result.
-/

theorem type_unique {t : Term} {T1 : Ty} (h1 : ⊢ t : T1) :
    ∀ T2, (⊢ t : T2) → T1 = T2 := by
  sorry

end Typing



section Canonical_forms

/-
## Canonical forms

To prove progress we need to know what the *values* of each type look like.
For example, a value of type `Bool` cannot be `0`: it must be `true` or `false`.
These results are called **canonical forms** lemmas.
They are proved by cases on the value, and by inversion on the typing derivation.
-/

theorem canonical_bool {v : Term} (hv : Value v) (ht : ⊢ v : Ty.bool) :
    v = Term.tru  ∨  v = Term.fls := by
  cases hv with
  | tru =>
    left
    rfl
  | fls =>
    right
    rfl
  | num hn =>
    cases hn with
    | zero => cases ht        -- ht : Typing 0 Bool; impossible
    | succ _ => cases ht      -- ht : Typing (succ t) Bool; impossible


/-
__Exercise (difficulty: 1/4)__ A value of type `Nat` is a numeric value.
-/

theorem canonical_nat {v : Term} (hv : Value v) (ht : ⊢ v : Ty.nat) :
    NumValue v := by
  sorry

end Canonical_forms



section Progress

/-
## Progress

**Progress**: a (closed), well-typed term is a value, or it makes a step.

    ⊢ t : T   implies   t is a value, or   t ---> t'   for some t'

The proof is by **rule induction on the typing derivation**: there is a case for each
typing rule, and in the cases of `T-If`, `T-Succ`, `T-Pred`, `T-IsZero` we have an
induction hypothesis for the premise.

To keep the proof small, we prove each non-trivial case as a separate lemma, and we
combine them at the end.

The most interesting one is the conditional: the induction hypothesis for the guard `t0`
tells us that `t0` is a value, or it makes a step.
* if `t0` is a value, since `⊢ t0 : Bool`, by canonical forms `t0` is `true` or `false`,
  and then `E-IfTrue` or `E-IfFalse` applies;
* if `t0` makes a step, `E-If` applies.

Here is where the *typing* of the guard is used: without `⊢ t0 : Bool`, the guard could be
`0` and the conditional would be stuck.
-/

theorem progress_ite {t0 t1 t2 : Term}
    (h0 : ⊢ t0 : Ty.bool)
    (ih0 : Value t0 ∨ ∃ t', Step t0 t') :
    ∃ t', Step (Term.ite t0 t1 t2) t' := by
  rcases ih0 with hv | ⟨t0', hs⟩
  · rcases canonical_bool hv h0 with h | h
    · rw [h]
      exists t1
      apply Step.E_IfTrue
    · rw [h]
      exists t2
      apply Step.E_IfFalse
  · exists Term.ite t0' t1 t2
    apply Step.E_If hs


/-
__Exercise (difficulty: 2/4)__ The case of `succ t1`, with `⊢ t1 : Nat`.

Hint: by the induction hypothesis, `t1` is a value or it makes a step.
* If `t1` is a value, then `succ t1` is a value: use `Value.num`, `NumValue.succ`, and
  the canonical forms lemma for `Nat`;
* if `t1 ---> t1'`, then `E-Succ` applies.
-/

theorem progress_succ {t1 : Term}
    (h1 : ⊢ t1 : Ty.nat)
    (ih1 : Value t1  ∨  ∃ t', Step t1 t') :
    Value t1.succ  ∨  ∃ t', Step t1.succ t' := by
  sorry


/-
__Exercise (difficulty: 2/4)__ The case of `iszero t1`, with `⊢ t1 : Nat`.
It is similar to the previous one: the term makes a step, with result `true` or `false`.
-/

theorem progress_iszero {t1 : Term}
    (h1 : Typing t1 Ty.nat)
    (ih1 : Value t1 ∨ ∃ t', Step t1 t') :
    ∃ t', Step (Term.iszero t1) t' := by
  sorry


/-
__Exercise (difficulty: 3/4)__ The case of `pred t1`, with `⊢ t1 : Nat`.
Here `pred t1` is never a value: we prove that it makes a step.

Hint: by the induction hypothesis, `t1` is a value or it makes a step.
* If `t1 ---> t1'`, then `E-Pred` applies.
* If `t1` is a value, by canonical forms it is a numeric value. Use `cases` on the
  derivation of `NumValue t1`: for `zero`, `E-PredZero` applies; for `succ`, `E-PredSucc`
  applies, and the witness is the predecessor, which Lean finds by unification:
  `exact ⟨_, Step.E_PredSucc hn'⟩`.
-/

theorem progress_pred {t1 : Term}
    (h1 : Typing t1 Ty.nat)
    (ih1 : Value t1 ∨ ∃ t', Step t1 t') :
    ∃ t', Step (Term.pred t1) t' := by
  sorry



/-
__Exercise (difficulty: 2/4)__ Prove the **progress theorem**, combining the previous lemmas.

Hint: by induction on the typing derivation (`induction ht with`). The cases `T_True`,
`T_False` and `T_Zero` give a value. The other cases are the previous lemmas, applied to the
premises and to the induction hypotheses; remember that `progress_pred`, `progress_ite` and
`progress_iszero` prove only the *second* disjunct, so first choose `right`.
-/

theorem progress {t : Term} {T : Ty} (ht : Typing t T) :
    Value t ∨ ∃ t', Step t t' := by
  sorry


/-
A well-typed normal form is a value. This is the typed version of the result of the
previous lab, which for booleans did not require any assumption on types.

__Exercise (difficulty: 2/4)__ Prove it using progress.
-/

theorem well_typed_normal_is_value {t : Term} {T : Ty}
    (ht : ⊢ t : T) (hn : NormalForm t) : Value t := by
  sorry

end Progress



section Preservation

/-
## Preservation

**Preservation**: if a term has type `T` and makes a step, the result has the same type `T`.

    ⊢ t : T   and   t ---> t'   imply   ⊢ t' : T

In TAPL, the proof is by induction on the typing derivation. We do it by
**induction on the derivation of the step** `t ---> t'`, which is simpler in Lean:
there is a case for each evaluation rule, and in each case we use `cases` to
invert the typing derivation of `t`.

As in the proof of type uniqueness, the typing derivation must stay *in the goal*
when we do the induction, because it depends on the term that changes from the premise
to the conclusion of `E-If`, `E-Succ`, ...: that is why the statement is written with
`∀ T, Typing t T → Typing t' T` after the step.

Where are the typing rules used?
* `E-IfTrue`: `if true then t1 else t2 ---> t1`. Inversion of `T-If` gives `⊢ t1 : T`. This
  is why the two branches of `T-If` must have the same type: otherwise we could not tell the
  type of the result.
* `E-PredSucc`: `pred (succ nv) ---> nv`. Inversion of `T-Pred` and of `T-Succ`
  gives `⊢ nv : Nat`.
* `E-IsZeroZero`: `iszero 0 ---> true`. The result has type `Bool`, as the type of `iszero`.
* `E-If`, `E-Succ`, `E-Pred`, `E-IsZero`: by inversion and the induction hypothesis on the
  subterm that makes a step.
-/

/-
__Exercise (difficulty: 3/4)__ Prove the **preservation theorem**.

Hint: by induction on `hs`, with one case for each rule. In every case start with
`intro T ht`, then use `cases ht` to invert the typing derivation.

For example, the case `E_IfTrue` is

    | E_IfTrue =>
      intro T ht
      cases ht with
      | T_If _ h1 _ => exact h1

and the case `E_Succ` (similar to `E_Pred`, `E_If` and `E_IsZero`) is

    | E_Succ _ ih =>
      intro T ht
      cases ht with
      | T_Succ h1 =>
        apply Typing.T_Succ
        apply ih
        exact h1

Here `ih : ∀ T, Typing t T → Typing t' T` is the induction hypothesis.
In the case `E_PredSucc` you need `cases` twice: one for `T-Pred` and one for `T-Succ`.
-/

theorem preservation {t t' : Term} (hs : Step t t') :
    ∀ T, (⊢ t : T) → (⊢ t' : T) := by
  sorry


/-
Preservation extends to *multi-step* evaluation: a well-typed term keeps its type
along the whole evaluation.

__Exercise (difficulty: 2/4)__ Prove that `t --->* t'` and `⊢ t : T` imply `⊢ t' : T`.

Hint: by induction on the derivation of `Star Step t t'`. In the case `step`, the
induction hypothesis says that the type is preserved from the second term to the last one.
-/

theorem preservation_star {t t' : Term} {T : Ty} (hst : Star Step t t') :
    (⊢ t : T) → (⊢ t' : T) := by
  sorry

end Preservation



section Type_safety

/-
## Type safety

We can now put together progress and preservation. Informally,

    "well-typed terms do not go wrong".

Formally: if `⊢ t : T` and `t --->* t'`, then `t'` is not stuck.

*Proof*: By preservation (for multi-step), `⊢ t' : T`. By progress, `t'` is a value or it makes
a step. Since a stuck term is a normal form that is not a value, `t'` cannot be stuck.
-/

/-
__Exercise (difficulty: 3/4)__ Prove type safety.
-/

#check progress

theorem type_safety {t t' : Term} {T : Ty}
    (ht : ⊢ t : T) (hst : Star Step t t') : ¬Stuck t' := by
  sorry


/-
Contrapositive: a stuck term is *not typable*. This is the way the type system is used in
practice: a term that is accepted by the type checker never gets stuck.

__Exercise (difficulty: 2/4)__ Prove that a stuck term is not typable.

Hint: conclude with `well_typed_normal_is_value`.
-/

theorem stuck_untypable {t : Term} (hs : Stuck t) : ¬ ∃ T, ⊢ t : T := by
  sorry

/-
We obtain again the result that we proved by hand for `if 0 then true else false`:
-/

example : ¬ ∃ T, ⊢ (Term.ite .zero .tru .fls) : T :=
  stuck_untypable stuck_ite_zero

/-
Note that the converse of `stuck_untypable` does not hold: `if true then 0 else false`
is not typable (`ite_branches_differ`), but it is not stuck: it makes a step to `0`.
Type systems are *conservative*: they reject some programs that would run correctly.
-/


/-
### Subject expansion fails

Preservation says that types are preserved by *forward* steps. The converse, called
**subject expansion**, does not hold: if `t ---> t'` and `⊢ t' : T`, it may happen
that `t` is not typable at all.

__Exercise (difficulty: 2/4)__ Prove that subject expansion fails: find `t`, `t'` and `T`
such that `t ---> t'`, `⊢ t' : T` and `t` is not typable with type `T`.

Hint: use `refine` to show a step of `t`, then apply one of the previous results.
-/

#check ite_branches_differ

theorem subject_expansion_fails :
    ∃ t t' T, Step t t' ∧ (⊢ t' : T) ∧ ¬ (⊢ t : T) := by
  sorry

end Type_safety
