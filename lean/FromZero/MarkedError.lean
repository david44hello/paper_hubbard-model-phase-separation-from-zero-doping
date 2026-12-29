-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PairAverage
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match Translated Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L) {θ : ℝ}

lemma pair_sum_bound (hg : Prescribed G) (hθ : 0 ≤ θ) (π : Pairs (V d L)) :
    (∑ t : V d L, ∑ a ∈ G.centers G.k, ∑ p ∈ π,
      |G.χsq G.k a (p.1-4 • t) - G.χsq G.k a (p.2-4 • t)|) ≤
      motionCap d * θ * torusSites d L * π.card +
        2 * torusSites d L * ((farPairs (d := d) (θ*G.sideAt G.k) π).card:ℝ) := by
  have he := Finset.sum_le_sum (s := π) (fun p _ => pair_motion G hg hθ p.1 p.2)
  rw [Finset.sum_comm (s := π),Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  simp_rw [Finset.sum_comm (s := π) (t := G.centers G.k)] at he
  refine he.trans_eq ?_
  unfold farPairs
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

def localPairError (X : Occupation d L) (a : V d L) :=
  |signedCount (d := d) (G.χsq G.k a) X - n G X G.k a|

theorem local_pair_bound (hg : Prescribed G) (hθ : 0 ≤ θ)
    {X : Occupation d L} {h : ℕ} (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h) :
    (∑ t : V d L, ∑ a ∈ G.centers G.k, localPairError G (occ (d := d) (-(4 • t)) X) a) ≤
      motionCap d * θ * torusSites d L * (doublons (d := d) X).card +
      2 * torusSites d L * mean (bare (d := d)) (defects (d := d) X) false
        (fun π => ((farPairs (d := d) (θ*G.sideAt G.k) π).card:ℝ)) := by
  let W := bare (d := d) (L := L)
  let R := defects (d := d) X
  let f := fun (t a : V d L) (π : Pairs (V d L)) =>
    ∑ p ∈ π, |G.χsq G.k a (p.1 - 4 • t) - G.χsq G.k a (p.2 - 4 • t)|
  have hstep (t a : V d L) :
      localPairError G (occ (d := d) (-(4 • t)) X) a ≤ mean W R false (f t a) := by
    have hc : (occ (d := d) (-(4 • t)) X).card = torusSites d L - h := by
      rw [occ,Finset.card_map,hX]
    refine (signed_error (d := d) (charge_allowed hh hc).1 (G.χsq G.k a)).trans_eq ?_
    rw [shift_mean]
    apply congrArg (mean W R false)
    funext π
    rw [matching,Finset.sum_image (edge_inj (d := d) (-(4 • t))).injOn]
    exact Finset.sum_congr rfl fun p _ => by simp only [Translated.edge,sub_eq_neg_add]
  have total := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => Finset.sum_le_sum (s := G.centers G.k) fun a _ => hstep t a)
  simp_rw [← mean_sum] at total
  let c := motionCap d * θ * torusSites d L * (doublons (d := d) X).card
  let g := fun π : Pairs (V d L) => ((farPairs (d := d) (θ*G.sideAt G.k) π).card:ℝ)
  have ha : allowed R := (charge_allowed hh hX).1
  have hz : 0 < partition W R false := positive_law (d := d) (bare_bounded d L) ha _
  have hsum : mean W R false (fun π => c + 2 * torusSites d L * g π) =
      c + 2 * torusSites d L * mean W R false g := by
    conv_rhs =>
      rw [← mean_mul,← mean_const W hz c]
    simp only [mean,mul_add,Finset.sum_add_distrib,add_div]
  refine total.trans (le_trans ?_ hsum.le)
  refine mean_mono_valid W (kernel_pos (n := d.toNat) (dist := distance (d := d))
    (fun _ _ => Real.sqrt_nonneg _)) (bare_bounded d L) ha false ?_
  intro π hπ
  have he : π.card = (doublons (d := d) X).card := by
    rw [← extract_doubles,← hπ.1,Finset.card_image_of_injOn hπ.2.2.1]
  have hb := pair_sum_bound G hg hθ π
  rw [he] at hb
  exact hb

def rotatedError (ψ : Vec d L) :=
  ∑ a ∈ G.centers G.k, countMean ψ (signedCount (d := d) (G.χsq G.k a))
    (fun X => n G X G.k a)

lemma pull_avg (t : V d L) {g : Occupation d L → ℝ}
    (hg : Spin.shiftSigns (d := d) t g) (ψ : Vec d L) (f : Occupation d L → ℝ) :
    avg (d := d) (Spin.pull (Spin.shiftO (d := d) t) g ψ) f =
      avg (d := d) ψ (fun X => f (occ (d := d) (-t) X)) := by
  refine Eq.trans ?_ (Equiv.sum_comp (Spin.shiftO (d := d) t).finsetCongr
    (fun X => ‖ψ X‖^2 * f (occ (d := d) (-t) X)))
  refine Finset.sum_congr rfl fun X _ => ?_
  change _ = ‖ψ (occ (d := d) t X)‖^2 * f (occ (d := d) (-t) (occ (d := d) t X))
  rw [occ_inverse,Spin.pull_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq,hg.1,one_mul]
  rfl

theorem translated_mark_error (hg : Prescribed G) (hθ : 0 ≤ θ)
    {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h)
    {g : V d L → Occupation d L → ℝ} (hs : ∀ t, Spin.shiftSigns (d := d) (4 • t) (g t)) :
    (∑ t : V d L, rotatedError G (Spin.pull (Spin.shiftO (d := d) (4 • t)) (g t) ψ)) ≤
      motionCap d * θ * torusSites d L * expect (D d L) ψ +
        2 * torusSites d L * farMean d (θ * G.sideAt G.k) ψ := by
  have he (φ : Vec d L) : rotatedError G φ =
      avg (d := d) φ (fun X => ∑ a ∈ G.centers G.k, localPairError G X a) := by
    unfold rotatedError countMean avg localPairError
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [he,pull_avg _ (hs _) ψ]
  unfold farMean avg
  rw [Finset.sum_comm,double_mean,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← Finset.mul_sum]
  by_cases hX : X.card = torusSites d L - h
  · refine (mul_le_mul_of_nonneg_left (local_pair_bound G hg hθ hh hX)
      (sq_nonneg ‖ψ X‖)).trans_eq ?_
    ring
  · simp [hψ X hX]

end FromZero
