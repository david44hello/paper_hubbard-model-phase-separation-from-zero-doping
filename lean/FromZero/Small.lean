-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Reduction
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
  {U ε b c₄ c₅ m c c₆ C a η B : ℝ}

lemma cost_lower (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U) (hs : 1 ≤ G.scale U 0)
    (s : G.Record) (X : Occupation d L) :
    P G U s X + Jcost G U b c₅ s X ≤ penalty G U b c₅ s X := by
  have hp := zero_lt_one.trans_le hu
  have hP : 0 ≤ P G U s X := pay_nonnegative G hp s X _
  have hJ := J_nonnegative G hp b c₅ s X
  exact add_le_add (le_mul_of_one_le_left hP (one_le_pow₀ hs))
    (le_mul_of_one_le_left hJ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hu))

lemma pay_aggregate (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U) (hs : 1 ≤ G.scale U 0)
    (ht : 0 < c₄) (hc : 2*c₄ ≤ unitPrice d b c) (hj : 2*c₄ ≤ c₆)
    (hg : 0 ≤ gapCost d U b m) (hm : MassAt G U b c₅)
    (hl : LeafBound G Z U b c₅ m c c₆ C a η) (hch : ChainBound G Z U ε b c₄ c₅ a)
    {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) :
    c₄ * leafMean G U b c₅ ψ ≤ grandCost Z U h ψ + (C+1)*a*h + η*volume d U L := by
  have hp := zero_lt_one.trans_le hu
  have hsum (s : G.Record) (hmem : s ∈ leaves G) :
      let f := branch G U b c₅ s ψ
      c₄ * avg (d := d) f (fun X => P G U s X + Jcost G U b c₅ s X) -
        (C*a*h + η*volume d U L) * ‖f‖^2 ≤
        grandCost Z U h f - c₄ * avg (d := d) f (penalty G U b c₅ s) := by
    let f := branch G U b c₅ s ψ
    have hsec : f ∈ sectorH d L h := branch_sector hψ s
    have hsup : Supported G U b c₅ s f := branch_supported s ψ
    refine le_trans ?_ (after_cost hp hc hj hl hh hmem hsec hsup)
    refine sub_le_sub ?_ le_rfl
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (div_nonneg hg (by norm_num)) (volume_nonnegative G hp s))
        (sq_nonneg _)))
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X _ => ?_) ht.le
    exact mul_le_mul_of_nonneg_left (cost_lower hu hr hs s X) (sq_nonneg _)
  have hle := Finset.sum_le_sum hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_norms hm,
    hn,one_pow,mul_one] at hle
  have he := hch.1 h hh ψ hψ hn
  unfold leafMean
  linarith only [hle,he]

def VoidLaw (d : Dim) :=
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M → ∀ c₅ ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
    ∀ G : Layout d L, rangeOf G M G.k U S → noContour G U b c₅

/-- At a fixed level the near-minimum tolerance can be chosen proportionally
to the requested per-volume error. -/
lemma small_bound (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U) (hs : 1 ≤ G.scale U 0)
    (ht : 0 < c₄) (hc : 2*c₄ ≤ unitPrice d b c) (hj : 2*c₄ ≤ c₆)
    (hg : 0 ≤ gapCost d U b m) (hm : MassAt G U b c₅)
    (hl : LeafBound G Z U b c₅ m c c₆ C a (c₄*η/2)) (hch : ChainBound G Z U ε b c₄ c₅ a)
    {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (he : |grandCost Z U h ψ| ≤ c₄*η/2 * volume d U L) :
    leafMean G U b c₅ ψ ≤ (C+1)/c₄*a*h + η*volume d U L := by
  have hle := pay_aggregate hu hr hs ht hc hj hg hm hl hch hh hψ hn
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ ht.ne']
  linarith only [hle,(abs_le.mp he).2]

theorem small_of_leaf (hl : FromZero.LeafLaw d)
    (hmass : MassLaw d) (hv : VoidLaw d) : SmallLaw d := by
  obtain ⟨b₀,hb₀,c,c₆,hc,hj,h⟩ := hl
  refine ⟨b₀,hb₀,fun D => ?_⟩
  obtain ⟨a,lim,chain,leaf⟩ := h D
  refine ⟨a,lim,chain,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  obtain ⟨M,hm,cmax,hmax,hL⟩ := leaf b hb
  have hbp := hb.1
  have hprice : 0 < unitPrice d b c := by unfold unitPrice; positivity
  refine ⟨M,hm,min cmax (min (unitPrice d b c/2) (c₆/2)),by positivity,?_⟩
  intro c₄ ht c₅ ht₅
  obtain ⟨ht,hcmax⟩ := ht
  rw [le_min_iff,le_min_iff] at hcmax
  have ht' : 2*c₄ ≤ unitPrice d b c := by linarith only [hcmax.2.1]
  have ht'' : 2*c₄ ≤ c₆ := by linarith only [hcmax.2.2]
  have h₅ : c₅ ∈ Set.Ioc (0:ℝ) 1 := ⟨ht₅.1,ht₅.2.trans (chain.1 c₄ ht).2⟩
  filter_upwards [chain.2 b hb' M hm c₄ ht c₅ ht₅, hL c₄ ⟨ht,hcmax.1⟩ c₅ ht₅,
    hv b hb' M hm c₅ h₅] with S hch hleaf hv
  obtain ⟨C,hC,hleaf⟩ := hleaf
  refine ⟨(C+1)/c₄,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),radius_large d,hch.2,hleaf,hv,
    critical_eventually d,initial_exists d] with U hu hr hc' hl hv hcrit hi
  have hp := zero_lt_one.trans_le hu
  have hx : (1-8*b)*critical d U ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨mul_pos (by linarith [hb'.2]) hcrit.1,?_⟩
    exact (mul_lt_of_lt_one_left hcrit.1 (by linarith [hb.1])).trans_le hcrit.2
  obtain ⟨m,hm'⟩ := support_exists (thermodynamicH d hp).2.1 hx
  have hs := scaled_contact (b := b) hp hb' hcrit hm'
  have hg := contact_gap_nonneg (b := b) hp hb' hcrit hm' hi
  intro k η he
  have hδ : 0 < c₄*η/2 := by positivity
  refine ⟨c₄*η/2,hδ,?_⟩
  filter_upwards [hl _ hs k _ hδ] with L hl
  intro inst Z hZ G hG
  have hG' : rangeOf G M G.k U S := ⟨hG.1,hG.2.1,rfl,hG.2.2.2⟩
  refine ⟨hv L G hG',?_⟩
  intro k' hk' _ ψ hψ hn he
  exact small_bound hu hr hG.1.2.2.2.1 ht ht' ht'' hg (hmass L G U b c₅)
    (hl Z hZ G hG) (hc' L Z hZ G hG') hk' hψ hn he

theorem small_conclusion (hl : proposition_6_1) (hmass : ∀ d, MassLaw d)
    (hv : ∀ d, VoidLaw d) : corollary_7_2 := fun d => small_of_leaf (hl d) (hmass d) (hv d)

end FromZero
