-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PassBound
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Circuit
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]
    {U κ s D₀ M : ℝ} {F B Q : Family d L}

def boundAfter (D₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, m => m
  | j+1, m => boundAfter D₀ j (costStep D₀ m)

lemma boundAfter_pos (hD : 0 < D₀) (hM : 0 < M) (n : ℕ) :
    0 < boundAfter D₀ n M := by
  induction n generalizing M with
  | zero => exact hM
  | succ _ ih => exact ih (costStep_pos hD hM)

def execute : List (GatePair d L) → Family d L → Family d L
  | [], F => F
  | p :: ps, F => execute ps (applyGate p F)

lemma execute_append (xs ys : List (GatePair d L)) (F : Family d L) :
    execute (xs ++ ys) F = execute ys (execute xs F) := by
  induction xs generalizing F with
  | nil => rfl
  | cons p ps ih => exact ih (applyGate p F)

lemma evolve_take (xs : List (GatePair d L)) (j : ℕ) (hj : j ≤ xs.length) :
    evolve (fun i => (entry xs i).1) (fun i => (entry xs i).2) j =
      execute (xs.take j) hops := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < xs.length := hj
    rw [evolve,ih (by omega),List.take_succ_eq_append_getElem hj',execute_append]
    simp only [entry,List.getElem?_eq_getElem hj',Option.getD_some,execute,applyGate]

lemma evolve_all (xs : List (GatePair d L)) :
    evolve (fun i => (entry xs i).1) (fun i => (entry xs i).2) xs.length =
      execute xs hops := by
  rw [evolve_take xs xs.length le_rfl,List.take_length]

def budgets (xs : List (GatePair d L)) (U κ s D₀ q : ℝ) :=
  ∀ p ∈ xs, Allowed U p ∧ 16 * weight κ p.1 / s ≤ q ∧ weight κ p.2 ≤ D₀

lemma budgets_tail {p : GatePair d L} {ps : List (GatePair d L)} {q : ℝ}
    (h : budgets (p::ps) U κ s D₀ q) (hs : 0 < s) :
    budgets ps U (κ-s) s D₀ q := by
  intro a ha
  obtain ⟨hp,hg,hw⟩ := h a (List.mem_cons_of_mem _ ha)
  have hκ : κ-s ≤ κ := sub_le_self _ hs.le
  exact ⟨hp,(div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_mono hκ a.1) (by norm_num : (0:ℝ) ≤ 16)) hs.le).trans hg,
    (weight_mono hκ _).trans hw⟩

theorem first_iterate {xs : List (GatePair d L)}
    (hu : 0 < U) (hD : 0 < D₀) (hM : 0 < M) (hs : 0 < s)
    (hk : xs.length * s ≤ κ) (hsmall : D₀/U ≤ 1/2)
    (hx : budgets xs U κ s D₀ (D₀/U)) (hf : Approx κ U M F B Q) :
    Approx (κ-xs.length*s) U (boundAfter D₀ xs.length M) (execute xs F)
      (firstOrder xs (B,Q)).1 (firstOrder xs (B,Q)).2 := by
  induction xs generalizing M F B Q κ with
  | nil => simpa [boundAfter,execute,firstOrder] using hf
  | cons p ps ih =>
    obtain ⟨hp,ha,hw⟩ := hx p List.mem_cons_self
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hk
    have hk' : ps.length * s ≤ κ-s := by linarith only [hk]
    have h₀ := (mul_nonneg (Nat.cast_nonneg _) hs.le).trans hk'
    have he := first_step hu hD hM h₀ (sub_lt_self κ hs) hsmall hp
      (by rwa [sub_sub_cancel]) hw hf
    rw [List.length_cons,boundAfter,execute,firstOrder_cons,Nat.cast_succ,
      show κ - ((ps.length:ℝ)+1)*s = κ-s-ps.length*s by ring]
    exact ih (costStep_pos hD hM) hk' (budgets_tail hx hs) he

theorem second_iterate {xs : List (GatePair d L)}
    (hu : 0 < U) (hD : 0 < D₀) (hM : 0 < M) (hs : 0 < s)
    (hk : xs.length * s ≤ κ) (hsmall : D₀/U^2 ≤ 1/2)
    (hx : budgets xs U κ s D₀ (D₀/U^2)) (hsupp : SupportedFamily F)
    (hf : weight κ F ≤ M) (he : weight κ (F-B) ≤ M/U^2) :
    weight (κ-xs.length*s) (execute xs F - (B-sumV xs)) ≤
      boundAfter D₀ xs.length M/U^2 := by
  induction xs generalizing M F B κ with
  | nil => simpa [boundAfter,execute,sumV] using he
  | cons p ps ih =>
    obtain ⟨hp,ha,hw⟩ := hx p List.mem_cons_self
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hk
    have hk' : ps.length * s ≤ κ-s := by linarith only [hk]
    have h₀ := (mul_nonneg (Nat.cast_nonneg _) hs.le).trans hk'
    obtain ⟨hs',hf',he'⟩ := second_step hu hD hM h₀ (sub_lt_self κ hs) hsmall hp
      (by rwa [sub_sub_cancel]) hw hsupp hf he
    rw [List.length_cons,boundAfter,execute,sumV_cons,← sub_sub,Nat.cast_succ,
      show κ - ((ps.length:ℝ)+1)*s = κ-s-ps.length*s by ring]
    exact ih (costStep_pos hD hM) hk' (budgets_tail hx hs) hs' hf' he'

end FromZero.Circuit
