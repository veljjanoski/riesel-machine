/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
Portions are adapted from google-deepmind/cryptids (commit 064db44), Copyright (c) 2026 Google LLC,
Apache 2.0 (text in the file LICENSE-APACHE):
* the tape and step helpers (`B0` to `stepL`), from `Cryptids/ErdosTernary15.lean`. Changes: written
  for this machine (`Machine 45 2`) and for the framework copy in `Riesel/Machines.lean`;
  `Tape.mkL` is `mkL` here; `mkL_B0` and `nSteps_cons` are added.
* the section "The primality test", from `Cryptids/Goldbach21.lean` and `Cryptids/Legendre21.lean`.
  Changes: state numbers renamed to the states of this machine; `Machine 25 2` to `Machine 45 2`;
  the machine name to `riesel45`; `Tape.mkL` to `mkL`; `testExit` to `texit`; in the lemmas taken
  from `Legendre21.lean`, its `sim6_d`, `sim6_accept`, `pass_11_to_6` replaced by the `_edit`
  lemmas of `Goldbach21.lean`; `step_nSteps`, `pass_11_b0`, `pass_11_bsucc` proved again here;
  the composite exit (`pass_15_b0_to_exit`, `pass_11_to_exit`, `texit`) and `tcfg6_pass_succ_dvd`
  adapted from the lemmas of the same names in `Legendre21.lean` (`texit` is its `testExit`). The
  entry and `test_eval` are new.
-/
import Riesel.Machines
import Mathlib.Data.Nat.Prime.Basic

/-!
# Riesel45

The 45-state machine `riesel45` halts on the blank tape if and only if every odd `k < 509203`
has an `n ≥ 1` with `k * 2 ^ n - 1` prime. The file starts with the machine and one step lemma
per cell, both generated from the table file `riesel_marks45.txt`; the proof follows.
-/

namespace ConjectureMachines.Riesel45

open Turing (Dir)
open StateTransition

/-- The 45-state machine. State `i` is row `i` of `riesel_marks45.txt`; `S` (`0`) is the start state. -/
def riesel45 : Machine 45 2 := Machine.ofRows [
  [some (1, .right, 1), some (1, .right, 10)],  -- 0 = S
  [some (0, .right, 2), some (0, .left, 3)],  -- 1 = f1_0
  [some (0, .right, 3), some (0, .right, 1)],  -- 2 = f1_1
  [some (1, .left, 3), some (1, .right, 4)],  -- 3 = f1_2
  [some (0, .right, 5), some (1, .right, 2)],  -- 4 = f1_3
  [some (1, .right, 6), some (0, .left, 5)],  -- 5 = f9_0
  [some (1, .left, 6), some (0, .right, 7)],  -- 6 = f9_1
  [some (1, .right, 8), some (1, .right, 7)],  -- 7 = f9_2
  [some (1, .left, 5), some (0, .right, 9)],  -- 8 = f9_3
  [some (0, .right, 6), some (0, .right, 42)],  -- 9 = f9_4
  [some (0, .right, 29), some (0, .right, 11)],  -- 10 = H
  [some (0, .right, 12), some (1, .right, 11)],  -- 11 = R1
  [some (1, .right, 13), some (1, .right, 12)],  -- 12 = R2
  [some (1, .left, 14), some (1, .left, 41)],  -- 13 = R3
  [some (0, .left, 15), some (1, .left, 14)],  -- 14 = L1
  [some (0, .left, 16), some (1, .left, 15)],  -- 15 = L2
  [some (0, .right, 18), some (1, .right, 17)],  -- 16 = L3
  [some (1, .right, 10), none],  -- 17 = L4
  [some (0, .right, 10), some (1, .left, 18)],  -- 18 = L5
  [some (0, .left, 20), some (0, .left, 19)],  -- 19 = W1
  [some (0, .left, 20), some (1, .right, 21)],  -- 20 = W2
  [some (1, .right, 22), none],  -- 21 = W3
  [some (1, .left, 23), none],  -- 22 = W4
  [some (0, .left, 44), some (1, .left, 23)],  -- 23 = X
  [some (1, .left, 25), some (0, .right, 28)],  -- 24 = D0
  [some (1, .left, 26), some (0, .right, 28)],  -- 25 = D1
  [some (1, .left, 27), some (0, .right, 28)],  -- 26 = D2
  [some (1, .left, 44), some (0, .right, 28)],  -- 27 = D3
  [some (0, .right, 0), some (1, .right, 28)],  -- 28 = ret
  [some (0, .right, 34), some (1, .right, 30)],  -- 29 = t0
  [some (0, .right, 21), some (1, .right, 31)],  -- 30 = t3
  [some (0, .left, 18), some (1, .right, 32)],  -- 31 = t4
  [some (0, .left, 19), some (0, .left, 13)],  -- 32 = t6
  [some (1, .right, 29), some (0, .left, 33)],  -- 33 = t9
  [some (1, .right, 34), some (0, .right, 35)],  -- 34 = t11
  [some (1, .right, 36), some (1, .right, 35)],  -- 35 = t12
  [some (0, .left, 37), some (0, .left, 39)],  -- 36 = t13
  [some (1, .left, 38), some (1, .left, 37)],  -- 37 = t14
  [some (1, .left, 18), some (0, .left, 42)],  -- 38 = t15
  [some (1, .left, 40), some (1, .left, 39)],  -- 39 = t20
  [some (0, .left, 41), some (0, .left, 33)],  -- 40 = t21
  [some (0, .right, 29), some (0, .left, 41)],  -- 41 = t22
  [some (1, .right, 43), some (1, .left, 42)],  -- 42 = t23
  [some (1, .right, 30), some (1, .right, 43)],  -- 43 = t24
  [none, some (1, .left, 24)]  -- 44 = Dm
]

/-! ## State names -/

abbrev qS : Fin 45 := 0
abbrev qf1_0 : Fin 45 := 1
abbrev qf1_1 : Fin 45 := 2
abbrev qf1_2 : Fin 45 := 3
abbrev qf1_3 : Fin 45 := 4
abbrev qf9_0 : Fin 45 := 5
abbrev qf9_1 : Fin 45 := 6
abbrev qf9_2 : Fin 45 := 7
abbrev qf9_3 : Fin 45 := 8
abbrev qf9_4 : Fin 45 := 9
abbrev qH : Fin 45 := 10
abbrev qR1 : Fin 45 := 11
abbrev qR2 : Fin 45 := 12
abbrev qR3 : Fin 45 := 13
abbrev qL1 : Fin 45 := 14
abbrev qL2 : Fin 45 := 15
abbrev qL3 : Fin 45 := 16
abbrev qL4 : Fin 45 := 17
abbrev qL5 : Fin 45 := 18
abbrev qW1 : Fin 45 := 19
abbrev qW2 : Fin 45 := 20
abbrev qW3 : Fin 45 := 21
abbrev qW4 : Fin 45 := 22
abbrev qX : Fin 45 := 23
abbrev qD0 : Fin 45 := 24
abbrev qD1 : Fin 45 := 25
abbrev qD2 : Fin 45 := 26
abbrev qD3 : Fin 45 := 27
abbrev qret : Fin 45 := 28
abbrev qt0 : Fin 45 := 29
abbrev qt3 : Fin 45 := 30
abbrev qt4 : Fin 45 := 31
abbrev qt6 : Fin 45 := 32
abbrev qt9 : Fin 45 := 33
abbrev qt11 : Fin 45 := 34
abbrev qt12 : Fin 45 := 35
abbrev qt13 : Fin 45 := 36
abbrev qt14 : Fin 45 := 37
abbrev qt15 : Fin 45 := 38
abbrev qt20 : Fin 45 := 39
abbrev qt21 : Fin 45 := 40
abbrev qt22 : Fin 45 := 41
abbrev qt23 : Fin 45 := 42
abbrev qt24 : Fin 45 := 43
abbrev qDm : Fin 45 := 44

/-! ## Tape and step helpers -/

/-- The all-blank half tape. -/
def B0 : ListBlank (Fin 2) := ListBlank.mk []

theorem B0_cons_zero : B0.cons 0 = B0 := ListBlank.cons_head_tail B0

/-- Head on the first cell of `L`. -/
def mkL (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head, L.tail, R⟩

@[simp] theorem mkL_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp [mkL]

@[simp] theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp [Tape.mk']

@[simp] theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

/-- `n` steps of `M` from `c`, or `none` if `M` halts first. -/
def nSteps (M : Machine 45 2) (n : ℕ) : Cfg 45 2 → Option (Cfg 45 2) :=
  Nat.rec (motive := fun _ => Cfg 45 2 → Option (Cfg 45 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    n

@[simp] theorem nSteps_zero (M : Machine 45 2) (c : Cfg 45 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine 45 2) (n : ℕ) (c : Cfg 45 2) :
    nSteps M (n + 1) c = (step M c).bind (nSteps M n) := rfl

theorem nSteps_reaches {M : Machine 45 2} {n : ℕ} {c c' : Cfg 45 2}
    (h : nSteps M n c = some c') : Reaches (step M) c c' := by
  induction n generalizing c with
  | zero =>
    injection h with h'
    subst h'
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, hstep, hrest⟩ := h
    exact Relation.ReflTransGen.head hstep (ih hrest)

theorem nSteps_add {M : Machine 45 2} (m n : ℕ) (c : Cfg 45 2) :
    nSteps M (m + n) c = (nSteps M m c).bind (nSteps M n) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine 45 2} {m n : ℕ} {c c₁ c₂ : Cfg 45 2}
    (h₁ : nSteps M m c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (m + n) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem nSteps_cons {M : Machine 45 2} {n : ℕ} {c c₁ c₂ : Cfg 45 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine 45 2} {c c₁ : Cfg 45 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine 45 2} {a b : Cfg 45 2}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine 45 2} {k : ℕ} (s : ℕ) {a b : Cfg 45 2}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

theorem stepR {q q' : Fin 45} {a b : Fin 2}
    (h : riesel45.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step riesel45 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 45} {a b : Fin 2}
    (h : riesel45.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step riesel45 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition table, one lemma per cell -/

theorem sS_0 (L R) : step riesel45 ⟨qS, ⟨0, L, R⟩⟩ = some ⟨qf1_0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS_1 (L R) : step riesel45 ⟨qS, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf1_0_0 (L R) : step riesel45 ⟨qf1_0, ⟨0, L, R⟩⟩ = some ⟨qf1_1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf1_0_1 (L R) : step riesel45 ⟨qf1_0, ⟨1, L, R⟩⟩ = some ⟨qf1_2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sf1_1_0 (L R) : step riesel45 ⟨qf1_1, ⟨0, L, R⟩⟩ = some ⟨qf1_2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf1_1_1 (L R) : step riesel45 ⟨qf1_1, ⟨1, L, R⟩⟩ = some ⟨qf1_0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf1_2_0 (L R) : step riesel45 ⟨qf1_2, ⟨0, L, R⟩⟩ = some ⟨qf1_2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf1_2_1 (L R) : step riesel45 ⟨qf1_2, ⟨1, L, R⟩⟩ = some ⟨qf1_3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf1_3_0 (L R) : step riesel45 ⟨qf1_3, ⟨0, L, R⟩⟩ = some ⟨qf9_0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf1_3_1 (L R) : step riesel45 ⟨qf1_3, ⟨1, L, R⟩⟩ = some ⟨qf1_1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf9_0_0 (L R) : step riesel45 ⟨qf9_0, ⟨0, L, R⟩⟩ = some ⟨qf9_1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf9_0_1 (L R) : step riesel45 ⟨qf9_0, ⟨1, L, R⟩⟩ = some ⟨qf9_0, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sf9_1_0 (L R) : step riesel45 ⟨qf9_1, ⟨0, L, R⟩⟩ = some ⟨qf9_1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf9_1_1 (L R) : step riesel45 ⟨qf9_1, ⟨1, L, R⟩⟩ = some ⟨qf9_2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf9_2_0 (L R) : step riesel45 ⟨qf9_2, ⟨0, L, R⟩⟩ = some ⟨qf9_3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf9_2_1 (L R) : step riesel45 ⟨qf9_2, ⟨1, L, R⟩⟩ = some ⟨qf9_2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf9_3_0 (L R) : step riesel45 ⟨qf9_3, ⟨0, L, R⟩⟩ = some ⟨qf9_0, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf9_3_1 (L R) : step riesel45 ⟨qf9_3, ⟨1, L, R⟩⟩ = some ⟨qf9_4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf9_4_0 (L R) : step riesel45 ⟨qf9_4, ⟨0, L, R⟩⟩ = some ⟨qf9_1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf9_4_1 (L R) : step riesel45 ⟨qf9_4, ⟨1, L, R⟩⟩ = some ⟨qt23, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sH_0 (L R) : step riesel45 ⟨qH, ⟨0, L, R⟩⟩ = some ⟨qt0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sH_1 (L R) : step riesel45 ⟨qH, ⟨1, L, R⟩⟩ = some ⟨qR1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR1_0 (L R) : step riesel45 ⟨qR1, ⟨0, L, R⟩⟩ = some ⟨qR2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR1_1 (L R) : step riesel45 ⟨qR1, ⟨1, L, R⟩⟩ = some ⟨qR1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR2_0 (L R) : step riesel45 ⟨qR2, ⟨0, L, R⟩⟩ = some ⟨qR3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR2_1 (L R) : step riesel45 ⟨qR2, ⟨1, L, R⟩⟩ = some ⟨qR2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR3_0 (L R) : step riesel45 ⟨qR3, ⟨0, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sR3_1 (L R) : step riesel45 ⟨qR3, ⟨1, L, R⟩⟩ = some ⟨qt22, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL1_0 (L R) : step riesel45 ⟨qL1, ⟨0, L, R⟩⟩ = some ⟨qL2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL1_1 (L R) : step riesel45 ⟨qL1, ⟨1, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL2_0 (L R) : step riesel45 ⟨qL2, ⟨0, L, R⟩⟩ = some ⟨qL3, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL2_1 (L R) : step riesel45 ⟨qL2, ⟨1, L, R⟩⟩ = some ⟨qL2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL3_0 (L R) : step riesel45 ⟨qL3, ⟨0, L, R⟩⟩ = some ⟨qL5, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sL3_1 (L R) : step riesel45 ⟨qL3, ⟨1, L, R⟩⟩ = some ⟨qL4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL4_0 (L R) : step riesel45 ⟨qL4, ⟨0, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL4_1 (L R : ListBlank (Fin 2)) : step riesel45 ⟨qL4, ⟨1, L, R⟩⟩ = none := rfl
theorem sL5_0 (L R) : step riesel45 ⟨qL5, ⟨0, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sL5_1 (L R) : step riesel45 ⟨qL5, ⟨1, L, R⟩⟩ = some ⟨qL5, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sW1_0 (L R) : step riesel45 ⟨qW1, ⟨0, L, R⟩⟩ = some ⟨qW2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sW1_1 (L R) : step riesel45 ⟨qW1, ⟨1, L, R⟩⟩ = some ⟨qW1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sW2_0 (L R) : step riesel45 ⟨qW2, ⟨0, L, R⟩⟩ = some ⟨qW2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sW2_1 (L R) : step riesel45 ⟨qW2, ⟨1, L, R⟩⟩ = some ⟨qW3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sW3_0 (L R) : step riesel45 ⟨qW3, ⟨0, L, R⟩⟩ = some ⟨qW4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sW3_1 (L R : ListBlank (Fin 2)) : step riesel45 ⟨qW3, ⟨1, L, R⟩⟩ = none := rfl
theorem sW4_0 (L R) : step riesel45 ⟨qW4, ⟨0, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sW4_1 (L R : ListBlank (Fin 2)) : step riesel45 ⟨qW4, ⟨1, L, R⟩⟩ = none := rfl
theorem sX_0 (L R) : step riesel45 ⟨qX, ⟨0, L, R⟩⟩ = some ⟨qDm, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sX_1 (L R) : step riesel45 ⟨qX, ⟨1, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD0_0 (L R) : step riesel45 ⟨qD0, ⟨0, L, R⟩⟩ = some ⟨qD1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD0_1 (L R) : step riesel45 ⟨qD0, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sD1_0 (L R) : step riesel45 ⟨qD1, ⟨0, L, R⟩⟩ = some ⟨qD2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD1_1 (L R) : step riesel45 ⟨qD1, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sD2_0 (L R) : step riesel45 ⟨qD2, ⟨0, L, R⟩⟩ = some ⟨qD3, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD2_1 (L R) : step riesel45 ⟨qD2, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sD3_0 (L R) : step riesel45 ⟨qD3, ⟨0, L, R⟩⟩ = some ⟨qDm, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD3_1 (L R) : step riesel45 ⟨qD3, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sret_0 (L R) : step riesel45 ⟨qret, ⟨0, L, R⟩⟩ = some ⟨qS, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sret_1 (L R) : step riesel45 ⟨qret, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st0_0 (L R) : step riesel45 ⟨qt0, ⟨0, L, R⟩⟩ = some ⟨qt11, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem st0_1 (L R) : step riesel45 ⟨qt0, ⟨1, L, R⟩⟩ = some ⟨qt3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st3_0 (L R) : step riesel45 ⟨qt3, ⟨0, L, R⟩⟩ = some ⟨qW3, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem st3_1 (L R) : step riesel45 ⟨qt3, ⟨1, L, R⟩⟩ = some ⟨qt4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st4_0 (L R) : step riesel45 ⟨qt4, ⟨0, L, R⟩⟩ = some ⟨qL5, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st4_1 (L R) : step riesel45 ⟨qt4, ⟨1, L, R⟩⟩ = some ⟨qt6, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st6_0 (L R) : step riesel45 ⟨qt6, ⟨0, L, R⟩⟩ = some ⟨qW1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st6_1 (L R) : step riesel45 ⟨qt6, ⟨1, L, R⟩⟩ = some ⟨qR3, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st9_0 (L R) : step riesel45 ⟨qt9, ⟨0, L, R⟩⟩ = some ⟨qt0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st9_1 (L R) : step riesel45 ⟨qt9, ⟨1, L, R⟩⟩ = some ⟨qt9, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st11_0 (L R) : step riesel45 ⟨qt11, ⟨0, L, R⟩⟩ = some ⟨qt11, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st11_1 (L R) : step riesel45 ⟨qt11, ⟨1, L, R⟩⟩ = some ⟨qt12, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem st12_0 (L R) : step riesel45 ⟨qt12, ⟨0, L, R⟩⟩ = some ⟨qt13, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st12_1 (L R) : step riesel45 ⟨qt12, ⟨1, L, R⟩⟩ = some ⟨qt12, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st13_0 (L R) : step riesel45 ⟨qt13, ⟨0, L, R⟩⟩ = some ⟨qt14, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st13_1 (L R) : step riesel45 ⟨qt13, ⟨1, L, R⟩⟩ = some ⟨qt20, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st14_0 (L R) : step riesel45 ⟨qt14, ⟨0, L, R⟩⟩ = some ⟨qt15, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem st14_1 (L R) : step riesel45 ⟨qt14, ⟨1, L, R⟩⟩ = some ⟨qt14, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem st15_0 (L R) : step riesel45 ⟨qt15, ⟨0, L, R⟩⟩ = some ⟨qL5, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem st15_1 (L R) : step riesel45 ⟨qt15, ⟨1, L, R⟩⟩ = some ⟨qt23, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st20_0 (L R) : step riesel45 ⟨qt20, ⟨0, L, R⟩⟩ = some ⟨qt21, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem st20_1 (L R) : step riesel45 ⟨qt20, ⟨1, L, R⟩⟩ = some ⟨qt20, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem st21_0 (L R) : step riesel45 ⟨qt21, ⟨0, L, R⟩⟩ = some ⟨qt22, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st21_1 (L R) : step riesel45 ⟨qt21, ⟨1, L, R⟩⟩ = some ⟨qt9, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st22_0 (L R) : step riesel45 ⟨qt22, ⟨0, L, R⟩⟩ = some ⟨qt0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem st22_1 (L R) : step riesel45 ⟨qt22, ⟨1, L, R⟩⟩ = some ⟨qt22, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem st23_0 (L R) : step riesel45 ⟨qt23, ⟨0, L, R⟩⟩ = some ⟨qt24, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st23_1 (L R) : step riesel45 ⟨qt23, ⟨1, L, R⟩⟩ = some ⟨qt23, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem st24_0 (L R) : step riesel45 ⟨qt24, ⟨0, L, R⟩⟩ = some ⟨qt3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem st24_1 (L R) : step riesel45 ⟨qt24, ⟨1, L, R⟩⟩ = some ⟨qt24, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sDm_0 (L R : ListBlank (Fin 2)) : step riesel45 ⟨qDm, ⟨0, L, R⟩⟩ = none := rfl
theorem sDm_1 (L R) : step riesel45 ⟨qDm, ⟨1, L, R⟩⟩ = some ⟨qD0, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

/-! ## Blocks -/

/-- `k` cells holding `a` in front of `L` (nearest first). -/
def rep (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k a) L

theorem rep_zero (a : Fin 2) (L : ListBlank (Fin 2)) : rep a 0 L = L := rfl

theorem rep_succ (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : rep a (k + 1) L = (rep a k L).cons a :=
  rfl

theorem rep_succ' (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : rep a (k + 1) L = rep a k (L.cons a) := by
  rw [rep, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem rep_add (a : Fin 2) (j k : ℕ) (L : ListBlank (Fin 2)) : rep a (j + k) L = rep a j (rep a k L) := by
  rw [rep, List.replicate_add, ListBlank.append_assoc]
  rfl

/-! ## Seed: from the blank tape to the first test entry -/

/-- From the blank tape the machine reaches, after 128 steps, the first test entry: `H` reads the
`0` between `K` and `B`, the tape is `C 0 K 0 B` with `C` the counter (`254600`, five groups of
four bits, each followed by a marker `1`, most significant group first, leading zeros blank),
`K = 11` (`k + 1` cells for `k = 1`) and `B = 11` (`k * 2 ^ n` cells for `n = 1`). The left part
is listed nearest first. -/
theorem seed_128 : nSteps riesel45 128 init =
    some ⟨qH, ⟨0, ListBlank.mk [1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1,
      1, 1], ListBlank.mk [1, 1]⟩⟩ := by
  rfl

/-! ## Sweeps and chained runs -/

/-- A state that reads `a`, writes `b` and moves right to itself crosses `k` cells `a`. -/
theorem sweepR {q : Fin 45} {a b : Fin 2}
    (h : ∀ L R, step riesel45 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons b) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps riesel45 k ⟨q, Tape.mk' L (rep a k R)⟩ = some ⟨q, Tape.mk' (rep b k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mk'_cons, h, Option.bind_some, ih, rep_succ']

/-- A state that reads `a`, writes `b` and moves left to itself crosses `k` cells `a`. -/
theorem sweepL {q : Fin 45} {a b : Fin 2}
    (h : ∀ L R, step riesel45 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, mkL L (R.cons b)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps riesel45 k ⟨q, mkL (rep a k L) R⟩ = some ⟨q, mkL L (rep b k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mkL_cons, h, Option.bind_some, ih, rep_succ']

/-- `c` reaches `c'` in some number of steps. -/
def Run (c c' : Cfg 45 2) : Prop := ∃ k, nSteps riesel45 k c = some c'

theorem Run.refl (c : Cfg 45 2) : Run c c := ⟨0, rfl⟩

theorem Run.trans {c c₁ c₂ : Cfg 45 2} (h₁ : Run c c₁) (h₂ : Run c₁ c₂) : Run c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {c c₁ c₂ : Cfg 45 2} (h₁ : step riesel45 c = some c₁) (h₂ : Run c₁ c₂) : Run c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {k : ℕ} {c c₁ c₂ : Cfg 45 2} (h₁ : nSteps riesel45 k c = some c₁) (h₂ : Run c₁ c₂) :
    Run c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {c c₁ : Cfg 45 2} (h : c = c₁) : Run c c₁ := h ▸ Run.refl c

/-! ## The primality test (states `t0`-`t24`; `t7` is `R3`, `t16` is `L5`)

Ported from `Cryptids/Goldbach21.lean` (google-deepmind/cryptids, Apache 2.0, Google LLC; the test of
the anonymous 2016 Goldbach machine, Yao and Leng's `goldbach_25`, Faldor and Firsching's
`goldbach_21`) and from `Cryptids/Legendre21.lean` (the `legendre_21` proof), by a script: the state
numbers of `Goldbach21.edited` are our `tN`, and every test path uses the cells of `edited`. The
composite exit (`pass_15_b0_to_exit`, `pass_11_to_exit`, `texit`) is adapted from the lemmas of
`Legendre21.lean` for its own exit. New here: the entry (`t0` on the block) and `test_eval`. -/

theorem step_nSteps {M : Machine 45 2} {n : ℕ} {c c₁ c₂ : Cfg 45 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ :=
  nSteps_cons h₁ h₂


theorem step_mkL_left {M : Machine 45 2} {q q' : Fin 45} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, mkL (L.cons a) R⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp [step, h, mkL, Tape.write, Tape.move]

theorem step_mkL_right {M : Machine 45 2} {q q' : Fin 45} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, h, mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_right {M : Machine 45 2} {q q' : Fin 45} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, h, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_left {M : Machine 45 2} {q q' : Fin 45} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp [step, h, mkL, Tape.mk', Tape.write, Tape.move]

theorem append_replicate_cons (k : ℕ) (b : Fin 2) (L : ListBlank (Fin 2)) :
    ListBlank.append (List.replicate k b) (L.cons b) =
      ListBlank.append (List.replicate (k + 1) b) L := by
  rw [List.replicate_succ', ListBlank.append_assoc, ListBlank.append, ListBlank.append]

theorem append_replicate_add (m n : ℕ) (b : Fin 2) (L : ListBlank (Fin 2)) :
    ListBlank.append (List.replicate m b) (ListBlank.append (List.replicate n b) L) =
      ListBlank.append (List.replicate (m + n) b) L := by
  rw [← ListBlank.append_assoc, ← List.replicate_add]

theorem nSteps_mkL_left_scan {M : Machine 45 2} {q : Fin 45} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q)) (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, mkL (ListBlank.append (List.replicate k a) L) R⟩ =
      some ⟨q, mkL L (ListBlank.append (List.replicate k b) R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mkL_left h]
    simp only [Option.bind_some]
    rw [ih (R.cons b), append_replicate_cons]

theorem nSteps_mk'_right_scan {M : Machine 45 2} {q : Fin 45} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q)) (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, Tape.mk' L (ListBlank.append (List.replicate k a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate k b) L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mk'_right h]
    simp only [Option.bind_some]
    rw [ih (L.cons b), append_replicate_cons]

def counterTape (A B : ℕ) (L_base : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate B 1)
    ((ListBlank.append (List.replicate A 1) (L_base.cons 0)).cons 0)

theorem nSteps_pass_11_to_13 {M : Machine 45 2}
    (h11_1 : M.transition qt11 1 = some (0, .right, qt12))
    (h12_1 : M.transition qt12 1 = some (1, .right, qt12))
    (h12_0 : M.transition qt12 0 = some (1, .right, qt13))
    (m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M (1 + (m + 1))
      ⟨qt11, Tape.mk' L ((ListBlank.append (List.replicate m 1) (R.cons 0)).cons 1)⟩ =
      some ⟨qt13, Tape.mk' (ListBlank.append (List.replicate (m + 1) 1) (L.cons 0)) R⟩ := by
  refine nSteps_bind_eq (step_one (step_mk'_right h11_1 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan h12_1 m _ _) ?_
  exact step_one (step_mk'_right h12_0 _ _)

theorem nSteps_pass_13_one_to_21 {M : Machine 45 2}
    (h13_1 : M.transition qt13 1 = some (0, .left, qt20))
    (h20_1 : M.transition qt20 1 = some (1, .left, qt20))
    (h20_0 : M.transition qt20 0 = some (1, .left, qt21))
    (m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M (1 + ((m + 1) + 1))
      ⟨qt13, Tape.mk' (ListBlank.append (List.replicate (m + 1) 1) (L.cons 0)) (R.cons 1)⟩ =
      some ⟨qt21, mkL L ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ := by
  refine nSteps_bind_eq (step_one (step_mk'_left h13_1 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan h20_1 (m + 1) _ _) ?_
  exact step_one (step_mkL_left h20_0 _ _)

theorem nSteps_pass_13_zero_to_15 {M : Machine 45 2} {b14 : Fin 2}
    (h13_0 : M.transition qt13 0 = some (0, .left, qt14))
    (h14_1 : M.transition qt14 1 = some (1, .left, qt14))
    (h14_0 : M.transition qt14 0 = some (b14, .left, qt15))
    (m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M (1 + ((m + 1) + 1))
      ⟨qt13, Tape.mk' (ListBlank.append (List.replicate (m + 1) 1) (L.cons 0)) (R.cons 0)⟩ =
      some ⟨qt15,
        mkL L ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons b14)⟩ := by
  refine nSteps_bind_eq (step_one (step_mk'_left h13_0 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan h14_1 (m + 1) _ _) ?_
  exact step_one (step_mkL_left h14_0 _ _)

theorem nSteps_pass_21_b0_to_11 {M : Machine 45 2} {q_mid : Fin 45}
    (h21_0 : M.transition qt21 0 = some (0, .left, qt22))
    (h22_1 : M.transition qt22 1 = some (0, .left, qt22))
    (h22_0 : M.transition qt22 0 = some (0, .right, q_mid))
    (hq_0 : M.transition q_mid 0 = some (0, .right, qt11))
    (h11_0 : M.transition qt11 0 = some (1, .right, qt11))
    (A : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M (1 + (A + (2 + A)))
      ⟨qt21, mkL (counterTape A 0 L_base) R⟩ =
      some ⟨qt11, Tape.mk' (counterTape 0 A L_base) R⟩ := by
  unfold counterTape
  simp only [List.replicate_zero, ListBlank.append]
  refine nSteps_bind_eq (step_one (step_mkL_left h21_0 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan h22_1 A _ _) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right h22_0 _ _)
      (step_one (by
        rw [List.replicate_succ, ListBlank.append]
        exact step_mk'_right hq_0 _ _))) ?_
  exact nSteps_mk'_right_scan h11_0 A _ _

theorem nSteps_pass_21_bsucc_to_11 {M : Machine 45 2} {q_mid : Fin 45}
    (h21_1 : M.transition qt21 1 = some (0, .left, qt9))
    (h9_1 : M.transition qt9 1 = some (0, .left, qt9))
    (h9_0 : M.transition qt9 0 = some (1, .right, q_mid))
    (hq_0 : M.transition q_mid 0 = some (0, .right, qt11))
    (h11_0 : M.transition qt11 0 = some (1, .right, qt11))
    (A b : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M (1 + (b + (2 + b)))
      ⟨qt21, mkL (counterTape A (b + 1) L_base) R⟩ =
      some ⟨qt11, Tape.mk' (counterTape (A + 1) b L_base) R⟩ := by
  unfold counterTape
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (step_mkL_left h21_1 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan h9_1 b _ _) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right h9_0 _ _)
      (step_one (by
        rw [List.replicate_succ, ListBlank.append]
        exact step_mk'_right hq_0 _ _))) ?_
  exact nSteps_mk'_right_scan h11_0 b _ _

theorem nSteps_pass_11_b0 {M : Machine 45 2} {q_mid : Fin 45}
    (h11_1 : M.transition qt11 1 = some (0, .right, qt12))
    (h12_1 : M.transition qt12 1 = some (1, .right, qt12))
    (h12_0 : M.transition qt12 0 = some (1, .right, qt13))
    (h13_1 : M.transition qt13 1 = some (0, .left, qt20))
    (h20_1 : M.transition qt20 1 = some (1, .left, qt20))
    (h20_0 : M.transition qt20 0 = some (1, .left, qt21))
    (h21_0 : M.transition qt21 0 = some (0, .left, qt22))
    (h22_1 : M.transition qt22 1 = some (0, .left, qt22))
    (h22_0 : M.transition qt22 0 = some (0, .right, q_mid))
    (hq_0 : M.transition q_mid 0 = some (0, .right, qt11))
    (h11_0 : M.transition qt11 0 = some (1, .right, qt11))
    (A m : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (1 + (A + (2 + A)))))
      ⟨qt11, Tape.mk' (counterTape A 0 L_base)
        ((ListBlank.append (List.replicate m 1) ((R.cons 1).cons 0)).cons 1)⟩ =
      some ⟨qt11, Tape.mk' (counterTape 0 A L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 h11_1 h12_1 h12_0 m _ _)
    (nSteps_bind_eq (nSteps_pass_13_one_to_21 h13_1 h20_1 h20_0 m _ _)
      (nSteps_pass_21_b0_to_11 h21_0 h22_1 h22_0 hq_0 h11_0 A _ _))

theorem nSteps_pass_11_bsucc {M : Machine 45 2} {q_mid : Fin 45}
    (h11_1 : M.transition qt11 1 = some (0, .right, qt12))
    (h12_1 : M.transition qt12 1 = some (1, .right, qt12))
    (h12_0 : M.transition qt12 0 = some (1, .right, qt13))
    (h13_1 : M.transition qt13 1 = some (0, .left, qt20))
    (h20_1 : M.transition qt20 1 = some (1, .left, qt20))
    (h20_0 : M.transition qt20 0 = some (1, .left, qt21))
    (h21_1 : M.transition qt21 1 = some (0, .left, qt9))
    (h9_1 : M.transition qt9 1 = some (0, .left, qt9))
    (h9_0 : M.transition qt9 0 = some (1, .right, q_mid))
    (hq_0 : M.transition q_mid 0 = some (0, .right, qt11))
    (h11_0 : M.transition qt11 0 = some (1, .right, qt11))
    (A b m : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (1 + (b + (2 + b)))))
      ⟨qt11, Tape.mk' (counterTape A (b + 1) L_base)
        ((ListBlank.append (List.replicate m 1) ((R.cons 1).cons 0)).cons 1)⟩ =
      some ⟨qt11, Tape.mk' (counterTape (A + 1) b L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 h11_1 h12_1 h12_0 m _ _)
    (nSteps_bind_eq (nSteps_pass_13_one_to_21 h13_1 h20_1 h20_0 m _ _)
      (nSteps_pass_21_bsucc_to_11 h21_1 h9_1 h9_0 hq_0 h11_0 A b _ _))

theorem nSteps_pass_15_bsucc_to_6_edit (A b : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps riesel45 (1 + (b + (1 + (b + 3))))
      ⟨qt15, mkL (counterTape A (b + 1) L_base) ((R.cons 1).cons 1)⟩ =
      some ⟨qt6, Tape.mk'
        ((ListBlank.append (List.replicate (A + b + 3) 1) (L_base.cons 0)).cons 1) R⟩ := by
  unfold counterTape
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (step_mkL_left (b := 0) (q' := qt23) rfl _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan (q := qt23) (a := 1) (b := 1) rfl b _ _) ?_
  refine nSteps_bind_eq (step_one (step_mkL_right (b := 1) (q' := qt24) rfl _ _)) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan (q := qt24) (a := 1) (b := 1) rfl b _ _) ?_
  have h_cnt : ListBlank.append (List.replicate b 1)
      ((ListBlank.append (List.replicate A 1) (L_base.cons 0)).cons 1) =
      ListBlank.append (List.replicate (A + b + 1) 1) (L_base.cons 0) := by
    rw [append_replicate_cons, append_replicate_add]
    have : b + 1 + A = A + b + 1 := by omega
    rw [this]
  rw [h_cnt]
  refine step_nSteps (step_mk'_right (b := 1) (q' := qt3) rfl _ _) ?_
  refine step_nSteps (step_mk'_right (b := 1) (q' := qt4) rfl _ _) ?_
  exact step_one (step_mk'_right (b := 1) (q' := qt6) rfl _ _)

theorem nSteps_pass_11_to_6_edit (A b m : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    nSteps riesel45 ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (1 + (b + (1 + (b + 3))))))
      ⟨qt11, Tape.mk' (counterTape A (b + 1) L_base)
        ((ListBlank.append (List.replicate m 1) ((R_end.cons 0).cons 0)).cons 1)⟩ =
      some ⟨qt6, Tape.mk' ((ListBlank.append (List.replicate (A + b + 3) 1) (L_base.cons 0)).cons 1)
        (ListBlank.append (List.replicate m 1) (R_end.cons 0))⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 rfl rfl rfl m _ _)
    (nSteps_bind_eq (nSteps_pass_13_zero_to_15 rfl rfl rfl m _ _)
      (nSteps_pass_15_bsucc_to_6_edit A b _ _))

theorem sim_state6_d_edit (k : ℕ) (L_base R_rest : ListBlank (Fin 2)) :
    let L_cnt := ListBlank.append (List.replicate (k + 2) 1) (L_base.cons 0)
    let R_mid := R_rest.cons 0
    nSteps riesel45 (2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + 1))))))
      ⟨qt6, Tape.mk' (L_cnt.cons 1) ((R_rest.cons 1).cons 1)⟩ =
      some ⟨qt0, Tape.mk' ((L_base.cons 0).cons 1)
        (ListBlank.append (0 :: (List.replicate k 0 ++ [1])) (R_mid.cons 1))⟩ := by
  dsimp only
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_left (b := 0) (q' := qR3) rfl _ _)
      (step_one (step_mkL_left (b := 1) (q' := qt22) rfl _ _))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan (q := qt22) (a := 1) (b := 0) rfl (k + 2) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right (b := 0) (q' := qt0) rfl _ _)
      (step_one (step_mk'_right (b := 0) (q' := qt11) rfl _ _))) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan (q := qt11) (a := 0) (b := 1) rfl (k + 1) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_right (b := 0) (q' := qt12) rfl _ _)
      (step_nSteps (step_mk'_right (b := 1) (q' := qt13) rfl _ _)
        (step_nSteps (step_mk'_left (b := 0) (q' := qt20) rfl _ _)
          (step_nSteps (step_mkL_left (b := 1) (q' := qt20) rfl _ _)
            (step_nSteps (step_mkL_left (b := 1) (q' := qt21) rfl _ _)
              (step_one (step_mkL_left (b := 0) (q' := qt9) rfl _ _))))))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan (q := qt9) (a := 1) (b := 0) rfl k _ _) ?_
  rw [append_replicate_cons, List.replicate_succ, ListBlank.append]
  apply step_one
  simpa [ListBlank.append_assoc] using
    step_mkL_right (M := riesel45) (q := qt9) (q' := qt0) (a := 0) (b := 1) rfl
      (L_base.cons 0) (ListBlank.append (0 :: List.replicate k 0) (((R_rest.cons 0).cons 1).cons 1))

theorem sim_state6_accept_edit (k : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    let L_cnt := ListBlank.append (List.replicate (k + 2) 1) (L_base.cons 0)
    nSteps riesel45 (2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + (1 + (k + 3))))))))
      ⟨qt6, Tape.mk' (L_cnt.cons 1) ((R_end.cons 0).cons 1)⟩ =
      some ⟨qt6, Tape.mk' ((L_cnt.cons 1).cons 1) (R_end.cons 0)⟩ := by
  dsimp only
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_left (b := 0) (q' := qR3) rfl _ _)
      (step_one (step_mkL_left (b := 1) (q' := qt22) rfl _ _))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan (q := qt22) (a := 1) (b := 0) rfl (k + 2) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right (b := 0) (q' := qt0) rfl _ _)
      (step_one (step_mk'_right (b := 0) (q' := qt11) rfl _ _))) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan (q := qt11) (a := 0) (b := 1) rfl (k + 1) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_right (b := 0) (q' := qt12) rfl _ _)
      (step_nSteps (step_mk'_right (b := 1) (q' := qt13) rfl _ _)
        (step_nSteps (step_mk'_left (b := 0) (q' := qt14) rfl _ _)
          (step_nSteps (step_mkL_left (b := 1) (q' := qt14) rfl _ _)
            (step_nSteps (step_mkL_left (b := 1) (q' := qt15) rfl _ _)
              (step_one (step_mkL_left (b := 0) (q' := qt23) rfl _ _))))))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan (q := qt23) (a := 1) (b := 1) rfl k _ _) ?_
  refine nSteps_bind_eq (step_one (step_mkL_right (b := 1) (q' := qt24) rfl _ _)) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan (q := qt24) (a := 1) (b := 1) rfl k _ _) ?_
  rw [append_replicate_cons]
  refine step_nSteps (step_mk'_right (b := 1) (q' := qt3) rfl _ _) ?_
  refine step_nSteps (step_mk'_right (b := 1) (q' := qt4) rfl _ _) ?_
  exact step_one (step_mk'_right (b := 1) (q' := qt6) rfl _ _)

def NoFactorFrom (k p : ℕ) : Prop :=
  ∀ d, k + 2 ≤ d → d < p → ¬ d ∣ p

def decNoFactorAux (p : ℕ) : ∀ (rem d : ℕ), Decidable (∀ x, d ≤ x → x < d + rem → ¬ x ∣ p)
  | 0, d => isTrue (fun x _ hx2 => absurd hx2 (by omega))
  | rem + 1, d =>
    if hd : d ∣ p then
      isFalse (fun h => h d (Nat.le_refl d) (by omega) hd)
    else
      match decNoFactorAux p rem (d + 1) with
      | isTrue hrest => isTrue (fun x hx1 hx2 => by
          rcases Nat.eq_or_lt_of_le hx1 with rfl | hgt
          · exact hd
          · exact hrest x (by omega) (by omega))
      | isFalse hn => isFalse (fun h => hn (fun x hx1 hx2 => h x (by omega) (by omega)))

instance instDecidableNoFactorFrom (k p : ℕ) : Decidable (NoFactorFrom k p) :=
  if hkp : k + 2 < p then
    match decNoFactorAux p (p - (k + 2)) (k + 2) with
    | isTrue h => isTrue (fun d hd1 hd2 => h d hd1 (by omega))
    | isFalse hn => isFalse (fun h => hn (fun d hd1 hd2 => h d hd1 (by omega)))
  else
    isTrue (fun d _ hd2 => absurd hd2 (by omega))

def IsPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ NoFactorFrom 0 p

instance instDecidableIsPrime (p : ℕ) : Decidable (IsPrime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ NoFactorFrom 0 p))

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, fun d hd1 hd2 _ => by omega⟩


theorem pass_11_b0 (A m : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps riesel45 ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (1 + (A + (2 + A)))))
      ⟨qt11, Tape.mk' (counterTape A 0 L_base)
        ((ListBlank.append (List.replicate m 1) ((R.cons 1).cons 0)).cons 1)⟩ =
      some ⟨qt11, Tape.mk' (counterTape 0 A L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ :=
  nSteps_pass_11_b0 (q_mid := qt0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl A m L_base R

theorem pass_11_bsucc (A b m : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps riesel45 ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (1 + (b + (2 + b)))))
      ⟨qt11, Tape.mk' (counterTape A (b + 1) L_base)
        ((ListBlank.append (List.replicate m 1) ((R.cons 1).cons 0)).cons 1)⟩ =
      some ⟨qt11, Tape.mk' (counterTape (A + 1) b L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ :=
  nSteps_pass_11_bsucc (q_mid := qt0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl A b m L_base R

/-- Our composite exit: `(t15, 0) = 1 L L5`, `L5` runs left over the restored block to the `0` left
of it. -/
theorem pass_15_b0_to_exit (A m : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    nSteps riesel45 ((A + 1) + 1)
      ⟨qt15, mkL (counterTape (A + 1) 0 L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R_end.cons 0)).cons 1)⟩ =
      some ⟨qL5, ⟨0, L_base, ListBlank.append (List.replicate (A + m + 4) 1) (R_end.cons 0)⟩⟩ := by
  unfold counterTape
  simp only [List.replicate_zero, ListBlank.append]
  refine step_nSteps (step_mkL_left (b := 1) (q' := qL5) rfl _ _) ?_
  have h := nSteps_mkL_left_scan (M := riesel45) (q := qL5) (a := 1) (b := 1) rfl (A + 1) (L_base.cons 0)
    (((ListBlank.append (List.replicate (m + 1) 1) (R_end.cons 0)).cons 1).cons 1)
  have h_rep : ListBlank.append (List.replicate (A + 1) 1)
      (((ListBlank.append (List.replicate (m + 1) 1) (R_end.cons 0)).cons 1).cons 1) =
      ListBlank.append (List.replicate (A + m + 4) 1) (R_end.cons 0) := by
    have h2 : ((ListBlank.append (List.replicate (m + 1) 1) (R_end.cons 0)).cons 1).cons 1 =
        ListBlank.append (List.replicate (m + 3) 1) (R_end.cons 0) := rfl
    rw [h2, append_replicate_add, show A + 1 + (m + 3) = A + m + 4 by omega]
  rw [h_rep, mkL_cons] at h
  exact h

theorem pass_11_to_exit (A m : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    nSteps riesel45 ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + ((A + 1) + 1)))
      ⟨qt11, Tape.mk' (counterTape (A + 1) 0 L_base)
        ((ListBlank.append (List.replicate m 1) ((R_end.cons 0).cons 0)).cons 1)⟩ =
      some ⟨qL5, ⟨0, L_base, ListBlank.append (List.replicate (A + m + 4) 1) (R_end.cons 0)⟩⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 rfl rfl rfl m _ _)
    (nSteps_bind_eq (nSteps_pass_13_zero_to_15 rfl rfl rfl m _ _)
      (pass_15_b0_to_exit A m _ _))


/-- Inside the test of `k + 3 + r`: `q6` on the block, `k + 2` is the next divisor to try,
`r + 1` cells of the block are right of the head.  `L.cons 0` is the tape left of the block,
`R.cons 0` the tape right of it. -/
def tcfg6 (L R : ListBlank (Fin 2)) (k r : ℕ) : Cfg 45 2 :=
  ⟨qt6, Tape.mk' ((ListBlank.append (List.replicate (k + 2) 1) (L.cons 0)).cons 1)
    (ListBlank.append (List.replicate (r + 1) 1) (R.cons 0))⟩

def tcfg11 (L R : ListBlank (Fin 2)) (A B m r : ℕ) : Cfg 45 2 :=
  ⟨qt11, Tape.mk' (counterTape A B L)
    ((ListBlank.append (List.replicate (m + 1) 1)
      ((ListBlank.append (List.replicate r 1) (R.cons 0)).cons 0)).cons 1)⟩

theorem tcfg11_step_b0 (L R : ListBlank (Fin 2)) (A m r' : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps riesel45 s (tcfg11 L R A 0 m (r' + 1)) = some (tcfg11 L R 0 A (m + 1) r') := by
  have h_rep : ListBlank.append (List.replicate (r' + 1) 1) (R.cons 0) =
      (ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1 := rfl
  unfold tcfg11
  rw [h_rep]
  have h := pass_11_b0 A (m + 1) L (ListBlank.append (List.replicate r' 1) (R.cons 0))
  exact ⟨_, by omega, h⟩

theorem tcfg11_step_bsucc (L R : ListBlank (Fin 2)) (A b m r' : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps riesel45 s (tcfg11 L R A (b + 1) m (r' + 1)) =
        some (tcfg11 L R (A + 1) b (m + 1) r') := by
  have h_rep : ListBlank.append (List.replicate (r' + 1) 1) (R.cons 0) =
      (ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1 := rfl
  unfold tcfg11
  rw [h_rep]
  have h := pass_11_bsucc A b (m + 1) L (ListBlank.append (List.replicate r' 1) (R.cons 0))
  exact ⟨_, by omega, h⟩

theorem tcfg11_drain (L R : ListBlank (Fin 2)) (k r A B m : ℕ)
    (hAB : A + B = k + 1) (hdvd : (k + 2) ∣ B + m + 2) :
    ∃ A' B', A' + B' = k + 1 ∧ (k + 2) ∣ B' + (m + r) + 2 ∧
      ∃ s, nSteps riesel45 s (tcfg11 L R A B m r) = some (tcfg11 L R A' B' (m + r) 0) := by
  induction r generalizing A B m with
  | zero =>
    exact ⟨A, B, hAB, by simpa using hdvd, 0, rfl⟩
  | succ r' ih =>
    cases B with
    | zero =>
      obtain ⟨s₁, _, hs₁⟩ := tcfg11_step_b0 L R A m r'
      have hdvd' : (k + 2) ∣ A + (m + 1) + 2 := by
        have h_eq : A + (m + 1) + 2 = (0 + m + 2) + (k + 2) := by omega
        rw [h_eq]
        exact Nat.dvd_add_self_right.mpr hdvd
      obtain ⟨A', B', hAB', hdvd'', s₂, hs₂⟩ := ih 0 A (m + 1) (by omega) hdvd'
      have h_mr : m + 1 + r' = m + (r' + 1) := by omega
      rw [h_mr] at hdvd'' hs₂
      exact ⟨A', B', hAB', hdvd'', s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
    | succ b =>
      obtain ⟨s₁, _, hs₁⟩ := tcfg11_step_bsucc L R A b m r'
      have hdvd' : (k + 2) ∣ b + (m + 1) + 2 := by
        have h_eq : b + (m + 1) + 2 = b + 1 + m + 2 := by omega
        rwa [h_eq]
      obtain ⟨A', B', hAB', hdvd'', s₂, hs₂⟩ := ih (A + 1) b (m + 1) (by omega) hdvd'
      have h_mr : m + 1 + r' = m + (r' + 1) := by omega
      rw [h_mr] at hdvd'' hs₂
      exact ⟨A', B', hAB', hdvd'', s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

theorem tcfg6_step_enter (L R : ListBlank (Fin 2)) (k r' : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps riesel45 s (tcfg6 L R k (r' + 1)) = some (tcfg11 L R 1 k 0 r') := by
  have h_rep : ListBlank.append (List.replicate (r' + 1 + 1) 1) (R.cons 0) =
      ((ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1).cons 1 := rfl
  unfold tcfg6 tcfg11
  rw [h_rep]
  have h1 := sim_state6_d_edit k L (ListBlank.append (List.replicate r' 1) (R.cons 0))
  have h0_to_11 (L_b R_m : ListBlank (Fin 2)) :
      nSteps riesel45 (1 + k)
        ⟨qt0, Tape.mk' ((L_b.cons 0).cons 1)
          (ListBlank.append (0 :: (List.replicate k 0 ++ [1])) R_m)⟩ =
        some ⟨qt11, Tape.mk' (counterTape 1 k L_b) (R_m.cons 1)⟩ := by
    rw [ListBlank.append, ListBlank.append_assoc, ListBlank.append, ListBlank.append]
    refine nSteps_bind_eq (step_one
      (step_mk'_right (M := riesel45) (q := qt0) (q' := qt11) (a := 0) (b := 0) rfl _ _)) ?_
    exact nSteps_mk'_right_scan (M := riesel45) (q := qt11) (a := 0) (b := 1) rfl k _ _
  have h := nSteps_bind_eq h1 (h0_to_11 L _)
  exact ⟨_, by omega, h⟩

theorem tcfg6_pass_succ_not_dvd (L R : ListBlank (Fin 2)) (k r' : ℕ)
    (hdvd : ¬ (k + 2) ∣ (k + 4 + r')) :
    ∃ s, 1 ≤ s ∧
      nSteps riesel45 s (tcfg6 L R k (r' + 1)) = some (tcfg6 L R (k + 1) r') := by
  obtain ⟨s₀, _, hs₀⟩ := tcfg6_step_enter L R k r'
  obtain ⟨A', B', hAB', hdvd', s₁, hs₁⟩ :=
    tcfg11_drain L R k r' 1 k 0 (by omega) (by simp)
  simp only [Nat.zero_add] at hdvd' hs₁
  cases B' with
  | zero =>
    exfalso
    apply hdvd
    have h_eq1 : k + 4 + r' = (r' + 2) + (k + 2) := by omega
    rw [h_eq1, Nat.dvd_add_self_right]
    simpa using hdvd'
  | succ b =>
    have h_fin := nSteps_pass_11_to_6_edit A' b (r' + 1) L R
    have h_k : A' + b + 3 = (k + 1) + 2 := by omega
    have h_fin' :
        nSteps riesel45 ((1 + (r' + 1 + 1)) + ((1 + ((r' + 1 + 1) + 1)) + (1 + (b + (1 + (b + 3))))))
          (tcfg11 L R A' (b + 1) r' 0) = some (tcfg6 L R (k + 1) r') := by
      unfold tcfg11 tcfg6
      simpa [List.replicate_zero, ListBlank.append, h_k] using h_fin
    exact ⟨_, by omega, nSteps_bind_eq hs₀ (nSteps_bind_eq hs₁ h_fin')⟩

/-- Exit of the test of `p` (a block of `p + 1` ones, restored). Prime: `t6` on the `0` right of the
block. Composite: `L5` on the `0` left of it. -/
def texit (L R : ListBlank (Fin 2)) (is_prime : Bool) (p : ℕ) : Cfg 45 2 :=
  if is_prime then
    ⟨qt6, Tape.mk' (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)) (R.cons 0)⟩
  else
    ⟨qL5, ⟨0, L, ListBlank.append (List.replicate (p + 1) 1) (R.cons 0)⟩⟩

theorem tcfg6_pass_succ_dvd (L R : ListBlank (Fin 2)) (k r' : ℕ)
    (hdvd : (k + 2) ∣ (k + 4 + r')) :
    ∃ s, 1 ≤ s ∧
      nSteps riesel45 s (tcfg6 L R k (r' + 1)) = some (texit L R false (k + 4 + r')) := by
  obtain ⟨s₀, _, hs₀⟩ := tcfg6_step_enter L R k r'
  obtain ⟨A', B', hAB', hdvd', s₁, hs₁⟩ :=
    tcfg11_drain L R k r' 1 k 0 (by omega) (by simp)
  simp only [Nat.zero_add] at hdvd' hs₁
  have hB0 : B' = 0 := by
    have h_eq1 : k + 4 + r' = (r' + 2) + (k + 2) := by omega
    have h_eq2 : B' + r' + 2 = B' + (r' + 2) := by omega
    rw [h_eq1, Nat.dvd_add_self_right] at hdvd
    rw [h_eq2] at hdvd'
    exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_left hdvd).mpr hdvd') (by omega)
  subst hB0
  have hA : A' = k + 1 := by omega
  subst hA
  have h_fin := pass_11_to_exit k (r' + 1) L R
  have h_p : k + (r' + 1) + 4 = (k + 4 + r') + 1 := by omega
  have h_fin' :
      nSteps riesel45 ((1 + (r' + 1 + 1)) + ((1 + ((r' + 1 + 1) + 1)) + ((k + 1) + 1)))
        (tcfg11 L R (k + 1) 0 r' 0) = some (texit L R false (k + 4 + r')) := by
    unfold tcfg11 texit
    simpa [List.replicate_zero, ListBlank.append, h_p] using h_fin
  exact ⟨_, by omega, nSteps_bind_eq hs₀ (nSteps_bind_eq hs₁ h_fin')⟩

theorem tcfg6_eval (L R : ListBlank (Fin 2)) (k r : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps riesel45 s (tcfg6 L R k r) =
        some (texit L R (decide (NoFactorFrom k (k + 3 + r))) (k + 3 + r)) := by
  induction r generalizing k with
  | zero =>
    have h_nf : NoFactorFrom k (k + 3 + 0) := by
      intro d hd1 hd2 hdvd
      have hd_eq : d = k + 2 := by omega
      subst hd_eq
      have h1 : (k + 2) ∣ 1 := by
        have h_add : (k + 2) ∣ (k + 2) + 1 := hdvd
        exact (Nat.dvd_add_right (Nat.dvd_refl (k + 2))).mp h_add
      have := Nat.le_of_dvd (by omega) h1
      omega
    rw [decide_eq_true h_nf]
    have h1 := sim_state6_accept_edit k L R
    have h_cnt :
        ((ListBlank.append (List.replicate (k + 2) 1) (L.cons 0)).cons 1).cons 1 =
        ListBlank.append (List.replicate (k + 3 + 1) 1) (L.cons 0) := rfl
    refine ⟨2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + (1 + (k + 3))))))), by omega, ?_⟩
    unfold tcfg6 texit
    simpa [Nat.add_zero, List.replicate_zero, ListBlank.append, h_cnt] using h1
  | succ r' ih =>
    have h_arith : k + 3 + (r' + 1) = k + 4 + r' := by omega
    rw [h_arith]
    by_cases hdvd : (k + 2) ∣ (k + 4 + r')
    · have h_nf : ¬ NoFactorFrom k (k + 4 + r') := fun h => h (k + 2) (by omega) (by omega) hdvd
      rw [decide_eq_false h_nf]
      exact tcfg6_pass_succ_dvd L R k r' hdvd
    · obtain ⟨s₁, _, hs₁⟩ := tcfg6_pass_succ_not_dvd L R k r' hdvd
      obtain ⟨s₂, _, hs₂⟩ := ih (k + 1)
      have h_arith2 : k + 1 + 3 + r' = k + 4 + r' := by omega
      rw [h_arith2] at hs₂
      have h_iff : NoFactorFrom k (k + 4 + r') ↔ NoFactorFrom (k + 1) (k + 4 + r') := by
        constructor
        · intro h d hd1 hd2
          exact h d (by omega) hd2
        · intro h d hd1 hd2
          rcases Nat.eq_or_lt_of_le hd1 with rfl | hd_gt
          · exact hdvd
          · exact h d (by omega) hd2
      have h_dec : decide (NoFactorFrom k (k + 4 + r')) =
          decide (NoFactorFrom (k + 1) (k + 4 + r')) := by
        simp [h_iff]
      rw [h_dec]
      exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩


/-! ### Our entry: `t0` on the first cell of the block -/

/-- Block of `3` (`p = 2`): `t0 t3 t4` run over it, `t6` reads the `0` right of it: prime. -/
theorem enter_three (L R : ListBlank (Fin 2)) :
    nSteps riesel45 3 ⟨qt0, Tape.mk' (L.cons 0) (rep 1 3 (R.cons 0))⟩ =
      some ⟨qt6, Tape.mk' (rep 1 3 (L.cons 0)) (R.cons 0)⟩ := by
  rw [rep_succ, mk'_cons]
  refine step_nSteps (st0_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine step_nSteps (st3_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine step_one (st4_1 _ _)

/-- Block of `2` (`p = 1`): `t0 t3` run over it, `(t4, 0) = 0 L L5`, `L5` runs back: composite. -/
theorem enter_two (L R : ListBlank (Fin 2)) :
    nSteps riesel45 5 ⟨qt0, Tape.mk' (L.cons 0) (rep 1 2 (R.cons 0))⟩ =
      some ⟨qL5, ⟨0, L, rep 1 2 (R.cons 0)⟩⟩ := by
  rw [rep_succ, mk'_cons]
  refine step_nSteps (st0_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine step_nSteps (st3_1 _ _) ?_
  rw [rep_zero, mk'_cons]
  refine step_nSteps (st4_0 _ _) ?_
  rw [mkL_cons]
  refine step_nSteps (sL5_1 _ _) ?_
  rw [mkL_cons]
  refine step_nSteps (sL5_1 _ _) ?_
  rw [mkL_cons]
  exact rfl

/-- Block of `r + 4` (`p = r + 3`): after `t0 t3 t4`, `t6` is in the test configuration
`tcfg6 L R 0 r`. -/
theorem enter_ge4 (L R : ListBlank (Fin 2)) (r : ℕ) :
    nSteps riesel45 3 ⟨qt0, Tape.mk' (L.cons 0) (rep 1 (r + 4) (R.cons 0))⟩ = some (tcfg6 L R 0 r) := by
  rw [show r + 4 = r + 1 + 1 + 1 + 1 by omega, rep_succ, mk'_cons]
  refine step_nSteps (st0_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine step_nSteps (st3_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  exact step_one (st4_1 _ _)

/-- Upstream's `IsPrime` is Mathlib's `Nat.Prime` (`Nat.prime_def_lt'`). -/
theorem isPrime_iff (p : ℕ) : IsPrime p ↔ Nat.Prime p := Nat.prime_def_lt'.symm

/-- **The test**, for our entry: `t0` on the first cell of a block of `b ≥ 2` ones. -/
theorem test_eval (L R : ListBlank (Fin 2)) (b : ℕ) (hb : 2 ≤ b) :
    ∃ s, nSteps riesel45 s ⟨qt0, Tape.mk' (L.cons 0) (rep 1 b (R.cons 0))⟩ =
      some (texit L R (decide (IsPrime (b - 1))) (b - 1)) := by
  rcases Nat.lt_or_ge b 4 with hlt | hge
  · rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
    · have h1 : ¬ IsPrime 1 := fun h => by have := h.1; omega
      refine ⟨5, ?_⟩
      rw [enter_two, show (2 : ℕ) - 1 = 1 from rfl, decide_eq_false h1]
      rfl
    · refine ⟨3, ?_⟩
      rw [enter_three, show (3 : ℕ) - 1 = 2 from rfl, decide_eq_true isPrime_two]
      rfl
  · obtain ⟨r, rfl⟩ : ∃ r, b = r + 4 := ⟨b - 4, by omega⟩
    obtain ⟨s₂, _, hs₂⟩ := tcfg6_eval L R 0 r
    have h_prime_iff : IsPrime (r + 3) ↔ NoFactorFrom 0 (0 + 3 + r) := by
      unfold IsPrime
      rw [show 0 + 3 + r = r + 3 by omega]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have h_dec : decide (IsPrime (r + 3)) = decide (NoFactorFrom 0 (0 + 3 + r)) := by
      simp [h_prime_iff]
    rw [show r + 4 - 1 = r + 3 by omega, h_dec]
    rw [show 0 + 3 + r = r + 3 by omega] at hs₂ ⊢
    exact ⟨3 + s₂, nSteps_bind_eq (enter_ge4 L R r) hs₂⟩

/-! ## The walking-hole loop (states `H R1 R2 R3 L1 L2 L3 L4 L5`)

`H` on a source cell `1` writes a hole `0`; `R1` runs right over the rest of the source to the
separator `0`, `R2` over the target to the blank, `R2 R3` append two `1`s; `L1` runs back to the
separator, `L2` to the hole, `L3` reads the cell `x` left of the hole and `L4` (`x = 1`) or `L5`
(`x = 0`) writes `x` into the hole; `H` is on the next source cell. So the source cell becomes `x`:
restored when the source sits right of a `1` (copy mode, the source is `K` from its second cell),
erased when it sits right of a `0` (consume mode, the source is `B`). -/

/-- The loop tape: `H` on the source, `m` source cells from the head on, the separator, a target
of `t` ones, then blank; `X` left of the head, its first cell is the mode cell. -/
def loopCfg (X : ListBlank (Fin 2)) (m t : ℕ) : Cfg 45 2 :=
  ⟨qH, Tape.mk' X (rep 1 m ((rep 1 t B0).cons 0))⟩

/-- One trip, `x = 1`. -/
theorem trip_one (X : ListBlank (Fin 2)) (s t : ℕ) :
    Run (loopCfg (X.cons 1) (s + 1) t) (loopCfg ((X.cons 1).cons 1) s (t + 2)) := by
  unfold loopCfg
  rw [rep_succ, mk'_cons]
  refine Run.step (sH_1 _ _) ?_
  refine Run.sweep (sweepR sR1_1 s _ _) ?_
  rw [mk'_cons]
  refine Run.step (sR1_0 _ _) ?_
  refine Run.sweep (sweepR sR2_1 t _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR3_0 _ _) ?_
  rw [← rep_succ]
  refine Run.sweep (sweepL sL1_1 (t + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_0 _ _) ?_
  refine Run.sweep (sweepL sL2_1 s _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL3_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sL4_0 _ _) ?_
  rw [← rep_succ']
  exact Run.refl _

/-- One trip, `x = 0`. -/
theorem trip_zero (X : ListBlank (Fin 2)) (s t : ℕ) :
    Run (loopCfg (X.cons 0) (s + 1) t) (loopCfg ((X.cons 0).cons 0) s (t + 2)) := by
  unfold loopCfg
  rw [rep_succ, mk'_cons]
  refine Run.step (sH_1 _ _) ?_
  refine Run.sweep (sweepR sR1_1 s _ _) ?_
  rw [mk'_cons]
  refine Run.step (sR1_0 _ _) ?_
  refine Run.sweep (sweepR sR2_1 t _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR3_0 _ _) ?_
  rw [← rep_succ]
  refine Run.sweep (sweepL sL1_1 (t + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_0 _ _) ?_
  refine Run.sweep (sweepL sL2_1 s _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL3_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sL5_0 _ _) ?_
  rw [← rep_succ']
  exact Run.refl _

theorem trip (x : Fin 2) (X : ListBlank (Fin 2)) (s t : ℕ) :
    Run (loopCfg (X.cons x) (s + 1) t) (loopCfg ((X.cons x).cons x) s (t + 2)) := by
  obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
  · exact trip_zero X s t
  · exact trip_one X s t

/-- The whole loop over `m` source cells: every source cell becomes `x`, the target grows by
`2 m`, and `H` reads the separator. -/
theorem loop (x : Fin 2) : ∀ (m t : ℕ) (X : ListBlank (Fin 2)),
    Run (loopCfg (X.cons x) m t) (loopCfg (rep x m (X.cons x)) 0 (t + 2 * m)) := by
  intro m
  induction m with
  | zero => intro t X; exact Run.refl _
  | succ m ih =>
    intro t X
    refine (trip x X m t).trans ?_
    have h := ih (t + 2) (X.cons x)
    rw [show t + 2 + 2 * m = t + 2 * (m + 1) by omega, ← rep_succ'] at h
    exact h

/-- `H` on the separator is a test entry: `H` reads `0`, the target is right of it. -/
theorem loopCfg_zero (X : ListBlank (Fin 2)) (t : ℕ) :
    loopCfg X 0 t = ⟨qH, ⟨0, X, rep 1 t B0⟩⟩ := by
  unfold loopCfg
  rw [rep_zero, mk'_cons]

/-- Consume mode: the composite exit (`L5` reading the `0` left of a block `B` of `b` ones, the
tape blank right of `B`) reaches the next test entry: `B` is erased, the new block of `2 b` ones
starts right after it, so the gap grows by `b + 1` zeros. -/
theorem consume (Le : ListBlank (Fin 2)) (b : ℕ) :
    Run ⟨qL5, ⟨0, Le, rep 1 b B0⟩⟩ ⟨qH, ⟨0, rep 0 b (Le.cons 0), rep 1 (2 * b) B0⟩⟩ := by
  refine Run.step (sL5_0 _ _) ?_
  have h := loop 0 b 0 Le
  rw [loopCfg_zero, Nat.zero_add] at h
  unfold loopCfg at h
  rw [rep_zero, B0_cons_zero] at h
  exact h

/-- Copy mode: `S` on the first cell of `K` (`k + 1` ones, then blank) reaches the test entry of
`n = 1`: `K` is kept, a block of `2 k` ones follows it after one `0`. -/
theorem copy (Lc : ListBlank (Fin 2)) (k : ℕ) :
    Run ⟨qS, ⟨1, Lc, rep 1 k B0⟩⟩ ⟨qH, ⟨0, rep 1 k (Lc.cons 1), rep 1 (2 * k) B0⟩⟩ := by
  refine Run.step (sS_1 _ _) ?_
  have h := loop 1 k 0 Lc
  rw [loopCfg_zero, Nat.zero_add] at h
  unfold loopCfg at h
  rw [rep_zero, B0_cons_zero] at h
  exact h

/-! ## Prime path (states `W1 W2 W3 W4 X`)

The prime exit `(t6, 0) = 0 L W1`: `W1` erases `B` from the right and the `0` left of it, `W2`
runs left over the gap to the last cell of `K`, `W3 W4` append two ones to `K`, `X` runs left over
`K` to the separator and hands over to the counter (`Dm` on its nearest cell). -/

theorem rep_zero_B0 (n : ℕ) : rep 0 n B0 = B0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, B0_cons_zero]

/-- From the prime exit (`t6` on the `0` right of `B`, `b` cells; then the test entry cell, a gap
of `g` zeros, `K` of `k + 1` ones, the separator, the counter `Lc`) to `Dm` on the counter, with
`K` of `k + 3` ones and blank beyond. -/
theorem prime_path (Lc : ListBlank (Fin 2)) (k g b : ℕ) :
    Run ⟨qt6, ⟨0, rep 1 b ((rep 0 g (rep 1 (k + 1) (Lc.cons 0))).cons 0), B0⟩⟩
        ⟨qDm, mkL Lc ((rep 1 (k + 3) B0).cons 0)⟩ := by
  refine Run.step (st6_0 _ _) ?_
  refine Run.sweep (sweepL sW1_1 b _ _) ?_
  rw [mkL_cons]
  refine Run.step (sW1_0 _ _) ?_
  refine Run.sweep (sweepL sW2_0 g _ _) ?_
  rw [B0_cons_zero, rep_zero_B0, B0_cons_zero, rep_zero_B0, rep_succ, mkL_cons]
  refine Run.step (sW2_1 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sW3_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sW4_0 _ _) ?_
  rw [← rep_succ, ← rep_succ]
  refine Run.sweep (sweepL sX_1 (k + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sX_0 _ _) ?_
  rw [← rep_succ']
  exact Run.refl _

/-! ## Counter (states `Dm D0 D1 D2 D3 ret`)

Reams's binary counter: groups of four bits, each group followed (on the tape, right of it) by a
marker `1`, the most significant group leftmost. Read from the right (nearest first), a group is
its marker, then its bits least significant first. `Dm` reads a marker (`1 L D0`); `D0`-`D3` read
the bits: a `0` becomes `1` and the borrow goes on (`1 L`), a `1` becomes `0` and `ret` runs back
right over the ones to the separator (`0 R S`). A borrow past the top group makes `Dm` read a
blank: `(Dm, 0)` is undefined, the machine halts. The counter always has five groups. -/

/-- The `r` low bits of `u`, least significant first. -/
def bitsL : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | r + 1, u => (if u % 2 = 0 then 0 else 1) :: bitsL r (u / 2)

theorem bitsL_even (r u : ℕ) (h : u % 2 = 0) : bitsL (r + 1) u = 0 :: bitsL r (u / 2) := by
  simp [bitsL, h]

theorem bitsL_odd (r u : ℕ) (h : u % 2 = 1) : bitsL (r + 1) u = 1 :: bitsL r (u / 2) := by
  simp [bitsL, h]

/-- The cells of the counter value `c` in `G` groups, nearest first. -/
def ctrCells : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | G + 1, c => 1 :: (bitsL 4 (c % 16) ++ ctrCells G (c / 16))

/-- The state that reads the bit `4 - r` of a group (`r` bits of it still to read); `Dm` when the
group is done. -/
def Dst : ℕ → Fin 45
  | 0 => qDm
  | 1 => qD3
  | 2 => qD2
  | 3 => qD1
  | _ => qD0

theorem dst_one (r : ℕ) (hr : r < 4) (L R : ListBlank (Fin 2)) :
    step riesel45 ⟨Dst (r + 1), ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ := by
  obtain _ | _ | _ | _ | r := r
  · exact sD3_1 L R
  · exact sD2_1 L R
  · exact sD1_1 L R
  · exact sD0_1 L R
  · omega

theorem dst_zero (r : ℕ) (hr : r < 4) (L R : ListBlank (Fin 2)) :
    step riesel45 ⟨Dst (r + 1), ⟨0, L, R⟩⟩ = some ⟨Dst r, mkL L (R.cons 1)⟩ := by
  obtain _ | _ | _ | _ | r := r
  · exact sD3_0 L R
  · exact sD2_0 L R
  · exact sD1_0 L R
  · exact sD0_0 L R
  · omega

theorem append_cons (a : Fin 2) (l : List (Fin 2)) (L : ListBlank (Fin 2)) :
    ListBlank.append (a :: l) L = (ListBlank.append l L).cons a := rfl

/-- The bits of one group. `u ≥ 1`: the lowest `1` becomes `0`, the bits below it `1`, and `ret`
is back right of them and of the `j` ones already crossed. `u = 0`: all `r` bits become `1` and
`Dm` reads the next marker. -/
theorem bits_dec : ∀ (r u : ℕ), r ≤ 4 → u < 2 ^ r → ∀ (Lt Rr : ListBlank (Fin 2)) (j : ℕ),
    (1 ≤ u → Run ⟨Dst r, mkL (ListBlank.append (bitsL r u) Lt) (rep 1 j Rr)⟩
        ⟨qret, Tape.mk' (rep 1 j (ListBlank.append (bitsL r (u - 1)) Lt)) Rr⟩) ∧
    (u = 0 → Run ⟨Dst r, mkL (ListBlank.append (bitsL r u) Lt) (rep 1 j Rr)⟩
        ⟨qDm, mkL Lt (rep 1 (j + r) Rr)⟩) := by
  intro r
  induction r with
  | zero =>
    intro u _ hu Lt Rr j
    refine ⟨fun h => by simp at hu; omega, fun h => ?_⟩
    exact Run.refl _
  | succ r ih =>
    intro u hr hu Lt Rr j
    have hu2 : u / 2 < 2 ^ r := by rw [pow_succ] at hu; omega
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · -- the bit is `0`: it becomes `1`, the borrow goes on
      rw [bitsL_even r u h0, append_cons, mkL_cons]
      have hs := dst_zero r (by omega) (ListBlank.append (bitsL r (u / 2)) Lt) (rep 1 j Rr)
      rw [← rep_succ] at hs
      obtain ⟨ih1, ih0⟩ := ih (u / 2) (by omega) hu2 Lt Rr (j + 1)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · refine Run.step hs ?_
        refine (ih1 (by omega)).trans (Run.eq ?_)
        rw [bitsL_odd r (u - 1) (by omega), show (u - 1) / 2 = u / 2 - 1 by omega, append_cons,
          ← rep_succ']
      · refine Run.step hs ?_
        refine (ih0 (by omega)).trans (Run.eq ?_)
        rw [show j + 1 + r = j + (r + 1) by omega]
    · -- the bit is `1`: it becomes `0`, `ret` runs back
      rw [bitsL_odd r u h1, append_cons, mkL_cons]
      refine ⟨fun _ => ?_, fun h => by omega⟩
      refine Run.step (dst_one r (by omega) _ _) ?_
      refine Run.sweep (sweepR sret_1 j _ _) (Run.eq ?_)
      rw [bitsL_even r (u - 1) (by omega), show (u - 1) / 2 = u / 2 by omega, append_cons]

/-- The whole counter of `G` groups: `c ≥ 1` is decremented and `ret` is back right of it;
`c = 0`: every cell becomes `1` and `Dm` reads the cell beyond the top group. -/
theorem ctr_dec : ∀ (G c : ℕ), c < 16 ^ G → ∀ (Lt Rr : ListBlank (Fin 2)) (j : ℕ),
    (1 ≤ c → Run ⟨qDm, mkL (ListBlank.append (ctrCells G c) Lt) (rep 1 j Rr)⟩
        ⟨qret, Tape.mk' (rep 1 j (ListBlank.append (ctrCells G (c - 1)) Lt)) Rr⟩) ∧
    (c = 0 → Run ⟨qDm, mkL (ListBlank.append (ctrCells G c) Lt) (rep 1 j Rr)⟩
        ⟨qDm, mkL Lt (rep 1 (j + 5 * G) Rr)⟩) := by
  intro G
  induction G with
  | zero =>
    intro c hc Lt Rr j
    refine ⟨fun h => by simp at hc; omega, fun h => ?_⟩
    exact Run.refl _
  | succ G ih =>
    intro c hc Lt Rr j
    have hc16 : c / 16 < 16 ^ G := by rw [pow_succ] at hc; omega
    have hm : c % 16 < 2 ^ 4 := Nat.mod_lt c (by decide)
    have hstart : ∀ c', ctrCells (G + 1) c' = 1 :: (bitsL 4 (c' % 16) ++ ctrCells G (c' / 16)) :=
      fun _ => rfl
    rw [hstart, append_cons, mkL_cons, ListBlank.append_assoc]
    have hs := sDm_1 (ListBlank.append (bitsL 4 (c % 16)) (ListBlank.append (ctrCells G (c / 16)) Lt))
      (rep 1 j Rr)
    rw [← rep_succ] at hs
    obtain ⟨b1, b0⟩ := bits_dec 4 (c % 16) le_rfl hm (ListBlank.append (ctrCells G (c / 16)) Lt) Rr
      (j + 1)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine Run.step hs ?_
      rcases Nat.eq_zero_or_pos (c % 16) with hz | hp
      · -- the low group is `0`: it becomes `1111`, the borrow goes to the next group
        obtain ⟨i1, -⟩ := ih (c / 16) hc16 Lt Rr (j + 1 + 4)
        refine (b0 hz).trans ((i1 (by omega)).trans (Run.eq ?_))
        rw [hstart, show (c - 1) % 16 = 15 by omega, show (c - 1) / 16 = c / 16 - 1 by omega,
          append_cons, ListBlank.append_assoc]
        rw [show j + 1 + 4 = j + 5 by omega, rep_add]
        rfl
      · refine (b1 hp).trans (Run.eq ?_)
        rw [hstart, show (c - 1) % 16 = c % 16 - 1 by omega, show (c - 1) / 16 = c / 16 by omega,
          append_cons, ListBlank.append_assoc, ← rep_succ']
    · refine Run.step hs ?_
      obtain ⟨-, i0⟩ := ih (c / 16) hc16 Lt Rr (j + 1 + 4)
      refine (b0 (by omega)).trans ((i0 (by omega)).trans (Run.eq ?_))
      rw [show j + 1 + 4 + 5 * G = j + 5 * (G + 1) by omega]

/-- The counter on the tape: five groups, blank beyond. -/
def ctr (c : ℕ) : ListBlank (Fin 2) := ListBlank.append (ctrCells 5 c) B0

/-- The test entry of `k`, `n` with counter `c` and a gap of `g` zeros: `H` reads the `0` left of
`B` (`k * 2 ^ n` ones, blank beyond); left of it the gap, `K` (`k + 1` ones), `0`, the counter. -/
def entry (c k n g : ℕ) : Cfg 45 2 :=
  ⟨qH, ⟨0, rep 0 g (rep 1 (k + 1) ((ctr c).cons 0)), rep 1 (k * 2 ^ n) B0⟩⟩

/-- After a prime, with `c ≥ 1`: the counter is decremented and the next `k` starts at `n = 1`. -/
theorem next_k (c k : ℕ) (h1 : 1 ≤ c) (hc : c < 16 ^ 5) :
    Run ⟨qDm, mkL (ctr c) ((rep 1 (k + 3) B0).cons 0)⟩ (entry (c - 1) (k + 2) 1 0) := by
  obtain ⟨d1, -⟩ := ctr_dec 5 c hc B0 ((rep 1 (k + 3) B0).cons 0) 0
  refine (d1 h1).trans ?_
  rw [rep_zero, mk'_cons]
  refine Run.step (sret_0 _ _) ?_
  rw [show k + 3 = (k + 2) + 1 by omega, rep_succ, mk'_cons]
  refine (copy _ (k + 2)).trans (Run.eq ?_)
  unfold entry ctr
  rw [rep_zero, ← rep_succ', show (k + 2) * 2 ^ 1 = 2 * (k + 2) by rw [Nat.pow_one, Nat.mul_comm]]

/-- After a prime, with `c = 0`: the machine halts. -/
theorem halt_k (k : ℕ) : ∃ c', Run ⟨qDm, mkL (ctr 0) ((rep 1 (k + 3) B0).cons 0)⟩ c' ∧
    step riesel45 c' = none := by
  obtain ⟨-, d0⟩ := ctr_dec 5 0 (by decide) B0 ((rep 1 (k + 3) B0).cons 0) 0
  refine ⟨_, d0 rfl, ?_⟩
  rw [mkL_B0]
  exact sDm_0 _ _

/-- The seed tape in this notation. -/
theorem tape_seed : ListBlank.mk [(1 : Fin 2), 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0,
      1, 1, 1, 1, 1, 1] = rep 0 0 (rep 1 (1 + 1) ((ctr 254600).cons 0)) := by
  rw [← ListBlank.mk_append_replicate_default _ 2]
  rfl

/-- The blank tape reaches the first test entry: counter `254600`, `k = 1`, `n = 1`, no gap. -/
theorem seed : Run init (entry 254600 1 1 0) := by
  refine ⟨128, ?_⟩
  rw [seed_128]
  unfold entry
  rw [← tape_seed]
  rfl

/-! ## One round

`TestSpec` is what the primality test does (proved in `test_spec` below): `t0` on the first cell of a
block `B` of `b ≥ 2` ones, the `0` left of `B`, anything `Lg` left of that, blank right of `B`.
If `b - 1` is prime, the machine reaches `t6` reading the `0` right of `B`; otherwise `L5` reading
the `0` left of `B`. The tape is unchanged in both cases. -/

def TestSpec : Prop := ∀ (Lg : ListBlank (Fin 2)) (b : ℕ), 2 ≤ b →
  (Nat.Prime (b - 1) →
    Run ⟨qt0, Tape.mk' (Lg.cons 0) (rep 1 b B0)⟩ ⟨qt6, ⟨0, rep 1 b (Lg.cons 0), B0⟩⟩) ∧
  (¬ Nat.Prime (b - 1) →
    Run ⟨qt0, Tape.mk' (Lg.cons 0) (rep 1 b B0)⟩ ⟨qL5, ⟨0, Lg, rep 1 b B0⟩⟩)

theorem two_le_block (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : 2 ≤ k * 2 ^ n := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  calc 2 = 1 * 2 := rfl
    _ ≤ k * 2 ^ n := Nat.mul_le_mul hk h2

/-- A composite: the next `n`, the gap grows by `|B| + 1`. At least one step. -/
theorem round_comp (hT : TestSpec) (c k n g : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp : ¬ Nat.Prime (k * 2 ^ n - 1)) :
    ∃ t, nSteps riesel45 (t + 1) (entry c k n g) = some (entry c k (n + 1) (g + k * 2 ^ n + 1)) := by
  have hr : Run ⟨qt0, Tape.mk' ((rep 0 g (rep 1 (k + 1) ((ctr c).cons 0))).cons 0) (rep 1 (k * 2 ^ n) B0)⟩
      (entry c k (n + 1) (g + k * 2 ^ n + 1)) := by
    refine ((hT _ _ (two_le_block k n hk hn)).2 hp).trans ((consume _ _).trans (Run.eq ?_))
    unfold entry
    rw [← rep_succ, ← rep_add, show k * 2 ^ n + (g + 1) = g + k * 2 ^ n + 1 by omega,
      show k * 2 ^ (n + 1) = 2 * (k * 2 ^ n) by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]]
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, nSteps_cons (sH_0 _ _) ht⟩

/-- A prime with counter `c ≥ 1`: the next `k`, at `n = 1`, no gap. -/
theorem round_prime (hT : TestSpec) (c k n g : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp : Nat.Prime (k * 2 ^ n - 1)) (h1 : 1 ≤ c) (hc : c < 16 ^ 5) :
    Run (entry c k n g) (entry (c - 1) (k + 2) 1 0) := by
  refine Run.step (sH_0 _ _) ?_
  exact ((hT _ _ (two_le_block k n hk hn)).1 hp).trans ((prime_path _ _ _ _).trans (next_k c k h1 hc))

/-- A prime with counter `0`: the machine halts. -/
theorem round_halt (hT : TestSpec) (k n g : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp : Nat.Prime (k * 2 ^ n - 1)) :
    ∃ c', Run (entry 0 k n g) c' ∧ step riesel45 c' = none := by
  obtain ⟨c', hr, hs⟩ := halt_k k
  refine ⟨c', Run.step (sH_0 _ _) ?_, hs⟩
  exact ((hT _ _ (two_le_block k n hk hn)).1 hp).trans ((prime_path _ _ _ _).trans hr)

/-- `m` composites in a row from `n = 1`: at least `m` steps. -/
theorem comp_steps (hT : TestSpec) (c k : ℕ) (hk : 1 ≤ k) : ∀ m : ℕ,
    (∀ n, 1 ≤ n → n < 1 + m → ¬ Nat.Prime (k * 2 ^ n - 1)) →
    ∃ g t, m ≤ t ∧ nSteps riesel45 t (entry c k 1 0) = some (entry c k (1 + m) g) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, 0, le_rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨g, t, hmt, ht⟩ := ih (fun n h1 h2 => hm n h1 (by omega))
    obtain ⟨t', ht'⟩ := round_comp hT c k (1 + m) g hk (by omega) (hm (1 + m) (by omega) (by omega))
    exact ⟨_, t + (t' + 1), by omega, nSteps_bind_eq ht ht'⟩

/-! ## The whole run

The odd `k` are `2 i + 1`; the test entry of `k = 2 i + 1` at `n = 1` has counter `254600 - i`.
The last one, `i = 254600`, is `k = 509201`; its prime makes the machine halt. -/

/-- `k * 2 ^ n - 1` is prime for some `n ≥ 1`. -/
def Good (k : ℕ) : Prop := ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n - 1)

/-- With `Good k`, the first round of `k` (from `n = 1`) reaches the first prime. -/
theorem to_first_prime (hT : TestSpec) (c k : ℕ) (hk : 1 ≤ k) (hg : Good k) :
    ∃ n g, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n - 1) ∧ Run (entry c k 1 0) (entry c k n g) := by
  classical
  let n0 := Nat.find hg
  obtain ⟨h1, hp⟩ := Nat.find_spec hg
  have hmin : ∀ n, 1 ≤ n → n < 1 + (n0 - 1) → ¬ Nat.Prime (k * 2 ^ n - 1) :=
    fun n hn hlt hpn => Nat.find_min hg (show n < n0 by omega) ⟨hn, hpn⟩
  obtain ⟨g, t, -, ht⟩ := comp_steps hT c k hk (n0 - 1) hmin
  refine ⟨n0, g, h1, hp, ⟨t, ?_⟩⟩
  rw [ht, show 1 + (n0 - 1) = n0 by omega]

/-- If every odd `k` before `2 i + 1` is good, the machine reaches the entry of `2 i + 1`. -/
theorem reach (hT : TestSpec) : ∀ i, i ≤ 254600 → (∀ j, j < i → Good (2 * j + 1)) →
    Run init (entry (254600 - i) (2 * i + 1) 1 0) := by
  intro i
  induction i with
  | zero => intro _ _; exact seed
  | succ i ih =>
    intro hi hg
    obtain ⟨n, g, hn, hp, hr⟩ := to_first_prime hT (254600 - i) (2 * i + 1) (by omega) (hg i (by omega))
    refine (ih (by omega) (fun j hj => hg j (by omega))).trans (hr.trans ?_)
    have h := round_prime hT (254600 - i) (2 * i + 1) n g (by omega) hn hp (by omega)
      (lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
    rw [show 254600 - i - 1 = 254600 - (i + 1) by omega, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega] at h
    exact h

/-- The machine halts on the blank tape if and only if every odd `k < 509203` has an `n ≥ 1`
with `k * 2 ^ n - 1` prime, provided the test does what `TestSpec` says. -/
theorem halts_iff_of_test (hT : TestSpec) : ConjectureMachines.Halts riesel45 ↔
    ∀ k, Odd k → k < 509203 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n - 1) := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨K, hK⟩ := reaches_imp_nSteps hreach
    intro k hodd hlt
    by_contra hbad
    classical
    -- the first bad odd number
    have hex : ∃ i, i ≤ 254600 ∧ ¬ Good (2 * i + 1) := by
      obtain ⟨i, rfl⟩ := hodd
      exact ⟨i, by omega, hbad⟩
    let i0 := Nat.find hex
    obtain ⟨hi0, hbad0⟩ := Nat.find_spec hex
    have hgood : ∀ j, j < i0 → Good (2 * j + 1) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj ⟨by omega, h⟩
    obtain ⟨t1, h1⟩ := reach hT i0 hi0 hgood
    have hall : ∀ n, 1 ≤ n → n < 1 + (K + 1) → ¬ Nat.Prime ((2 * i0 + 1) * 2 ^ n - 1) :=
      fun n hn _ hp => hbad0 ⟨n, hn, hp⟩
    obtain ⟨g, t, ht, h2⟩ := comp_steps hT (254600 - i0) (2 * i0 + 1) (by omega) (K + 1) hall
    have := nSteps_bind_eq h1 h2
    rw [nSteps_eq_none_of_step_none (t1 + t) hK hnone (by omega)] at this
    cases this
  · intro hall
    have hgood : ∀ j, j < 254600 → Good (2 * j + 1) :=
      fun j hj => hall (2 * j + 1) ⟨j, rfl⟩ (by omega)
    have h1 := reach hT 254600 le_rfl hgood
    obtain ⟨n, g, hn, hp, hr⟩ := to_first_prime hT 0 509201 (by omega) (hall 509201 ⟨254600, rfl⟩ (by omega))
    obtain ⟨c', hc', hs⟩ := round_halt hT 509201 n g (by omega) hn hp
    obtain ⟨t, ht⟩ := h1.trans (hr.trans hc')
    rw [Part.dom_iff_mem]
    exact ⟨c', mem_eval'.mpr ⟨nSteps_reaches ht, hs⟩⟩

/-! ## The test, and the main theorem -/

/-- `TestSpec` holds: `test_eval` with nothing but blank right of the block. -/
theorem test_spec : TestSpec := by
  intro Lg b hb
  obtain ⟨s, hs⟩ := test_eval Lg B0 b hb
  rw [B0_cons_zero] at hs
  have hb1 : b - 1 + 1 = b := by omega
  have e1 : texit Lg B0 true (b - 1) = ⟨qt6, ⟨0, rep 1 b (Lg.cons 0), B0⟩⟩ := by
    unfold texit
    simp only [↓reduceIte]
    rw [hb1, B0_cons_zero, mk'_B0]
    rfl
  have e0 : texit Lg B0 false (b - 1) = ⟨qL5, ⟨0, Lg, rep 1 b B0⟩⟩ := by
    unfold texit
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb1, B0_cons_zero]
    rfl
  constructor
  · intro hp
    rw [decide_eq_true ((isPrime_iff _).2 hp), e1] at hs
    exact ⟨s, hs⟩
  · intro hp
    rw [decide_eq_false (fun h => hp ((isPrime_iff _).1 h)), e0] at hs
    exact ⟨s, hs⟩

/-- **The 45-state machine halts on the blank tape if and only if every odd `k < 509203` has an
`n ≥ 1` with `k * 2 ^ n - 1` prime.** -/
theorem halts_riesel45_iff : ConjectureMachines.Halts riesel45 ↔
    ∀ k, Odd k → k < 509203 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n - 1) :=
  halts_iff_of_test test_spec

/-! ## The table, printed back

`tableText` prints `riesel45` in the format of `riesel_marks45.txt` (state names of the file, one
row per state, `---` for a halting cell); `tableText_eq` checks it against the rows of the file. -/

/-- The state names of `riesel_marks45.txt`, in file order. -/
def stateNames : List String := ["S", "f1_0", "f1_1", "f1_2", "f1_3", "f9_0", "f9_1", "f9_2", "f9_3", "f9_4", "H", "R1", "R2", "R3", "L1", "L2", "L3", "L4", "L5", "W1", "W2", "W3", "W4", "X", "D0", "D1", "D2", "D3", "ret", "t0", "t3", "t4", "t6", "t9", "t11", "t12", "t13", "t14", "t15", "t20", "t21", "t22", "t23", "t24", "Dm"]

def cellText : Option (Fin 2 × Dir × Fin 45) → String
  | none => "---"
  | some (w, d, q) =>
    toString w.val ++ (match d with | .left => " L " | .right => " R ") ++ stateNames.getD q.val "?"

def tableText : String :=
  "\n".intercalate ((List.finRange 45).map fun q => -- one row per state
    stateNames.getD q.val "?" ++ " " ++ cellText (riesel45.transition q 0) ++ " | " ++
      cellText (riesel45.transition q 1))

theorem tableText_eq : tableText =
    "S 1 R f1_0 | 1 R H\n" ++
    "f1_0 0 R f1_1 | 0 L f1_2\n" ++
    "f1_1 0 R f1_2 | 0 R f1_0\n" ++
    "f1_2 1 L f1_2 | 1 R f1_3\n" ++
    "f1_3 0 R f9_0 | 1 R f1_1\n" ++
    "f9_0 1 R f9_1 | 0 L f9_0\n" ++
    "f9_1 1 L f9_1 | 0 R f9_2\n" ++
    "f9_2 1 R f9_3 | 1 R f9_2\n" ++
    "f9_3 1 L f9_0 | 0 R f9_4\n" ++
    "f9_4 0 R f9_1 | 0 R t23\n" ++
    "H 0 R t0 | 0 R R1\n" ++
    "R1 0 R R2 | 1 R R1\n" ++
    "R2 1 R R3 | 1 R R2\n" ++
    "R3 1 L L1 | 1 L t22\n" ++
    "L1 0 L L2 | 1 L L1\n" ++
    "L2 0 L L3 | 1 L L2\n" ++
    "L3 0 R L5 | 1 R L4\n" ++
    "L4 1 R H | ---\n" ++
    "L5 0 R H | 1 L L5\n" ++
    "W1 0 L W2 | 0 L W1\n" ++
    "W2 0 L W2 | 1 R W3\n" ++
    "W3 1 R W4 | ---\n" ++
    "W4 1 L X | ---\n" ++
    "X 0 L Dm | 1 L X\n" ++
    "D0 1 L D1 | 0 R ret\n" ++
    "D1 1 L D2 | 0 R ret\n" ++
    "D2 1 L D3 | 0 R ret\n" ++
    "D3 1 L Dm | 0 R ret\n" ++
    "ret 0 R S | 1 R ret\n" ++
    "t0 0 R t11 | 1 R t3\n" ++
    "t3 0 R W3 | 1 R t4\n" ++
    "t4 0 L L5 | 1 R t6\n" ++
    "t6 0 L W1 | 0 L R3\n" ++
    "t9 1 R t0 | 0 L t9\n" ++
    "t11 1 R t11 | 0 R t12\n" ++
    "t12 1 R t13 | 1 R t12\n" ++
    "t13 0 L t14 | 0 L t20\n" ++
    "t14 1 L t15 | 1 L t14\n" ++
    "t15 1 L L5 | 0 L t23\n" ++
    "t20 1 L t21 | 1 L t20\n" ++
    "t21 0 L t22 | 0 L t9\n" ++
    "t22 0 R t0 | 0 L t22\n" ++
    "t23 1 R t24 | 1 L t23\n" ++
    "t24 1 R t3 | 1 R t24\n" ++
    "Dm --- | 1 L D0" := by
  decide +kernel

/-! ## Checks

The axiom lists below are checked: the build fails if any of them changes. -/

/-- info: 'ConjectureMachines.Riesel45.test_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms test_spec

/-- info: 'ConjectureMachines.Riesel45.halts_riesel45_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halts_riesel45_iff

/-- info: 'ConjectureMachines.Riesel45.tableText_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms tableText_eq

end ConjectureMachines.Riesel45
