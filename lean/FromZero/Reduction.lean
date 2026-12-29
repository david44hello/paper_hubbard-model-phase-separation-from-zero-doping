-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Sector
public import FromZero.Scaling
public import FromZero.Prescribed
public import FromZero.Aggregate
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {D : Setup} {U S b c c₆ c₄ c₅ C B m : ℝ} {M : ℕ} {a : Rate}

lemma scaled_contact (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hc : critical d U ∈ Set.Ioc (0:ℝ) 1) (hm : Contact d U b m) :
    supportAt d U b (polaronR d U ^ 2 * m) := by
  have hr := Sec1.rhoStarConst_pos d
  have hp := HubbardSurface.polaronR_pos d hu
  let V₀ := polaronR d U ^ d.toNat
  let r := polaronR d U ^ (-d.toReal)
  have hv : 0 < V₀ := pow_pos hp _
  have hi : V₀*r = 1 := inverse_volume d hu
  have hx : 0 < r := by unfold r; positivity
  have hs : rhoStarConst d ≤ V₀ := by
    rw [← scaled_critical d hu]
    exact mul_le_of_le_one_right hv.le hc.2
  have he : (1-8*b)*critical d U = upper d b * r := by
    rw [critical,ExactHubbard.upper,mul_assoc]
  refine ⟨⟨mul_nonneg (by linarith [hb.2]) hr.le,
    (mul_le_of_le_one_left hr.le (by linarith [hb.1])).trans hs⟩,?_⟩
  intro y hy
  have hz : y*r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hy.1 hx.le,(mul_le_mul_of_nonneg_right hy.2 hx.le).trans_eq hi⟩
  have hk := hm _ hz
  rw [he] at hk
  unfold scaled
  change polaronR d U ^ 2 * V₀ * hubEnergy d U (upper d b*r) +
    polaronR d U ^ 2 * m * (y - upper d b) ≤
    polaronR d U ^ 2 * V₀ * hubEnergy d U (y*r)
  have hw := mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg (polaronR d U)) hv.le)
  have hcancel := congrArg (fun x : ℝ => polaronR d U ^ 2 * m * (y - upper d b) * x) hi
  linarith only [hw,hcancel]

lemma contact_gap_nonneg (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hc : critical d U ∈ Set.Ioc (0:ℝ) 1) (hm : Contact d U b m)
    (hi : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0) :
    0 ≤ gapCost d U b (polaronR d U ^ 2 * m) := by
  have hx : (1-8*b)*critical d U ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos (by linarith [hb.2]) hc.1,
      (mul_le_of_le_one_left hc.1.le (by linarith [hb.1])).trans hc.2⟩
  have h := contact_order hu hi hm hx
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))) (by linarith [hb.1])) (Sec1.rhoStarConst_pos d).le

/-- The prescribed error is small also along the particular rounded sequence. -/
lemma decay_on_grid (ha : UniformFast S (a b c₅)) {s : ℝ} (hs : s ∈ Set.Icc S (S+1))
    {ℓ : ℕ → ℝ} (hg : ∀ k, s^(10^k : ℕ) ≤ ℓ k) :
    Tendsto (fun k => a b c₅ s k (ℓ k)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun r hr => Eventually.of_forall fun k => hr.trans_le (ha.1 s hs k _ (hg k))
  · intro r hr
    filter_upwards [ha.2 0 (r/2) (half_pos hr)] with k hk
    have h := hk s hs _ (hg k)
    rw [pow_zero,mul_one] at h
    exact h.trans_lt (half_lt_self hr)

def MassLaw (d : Dim) :=
  ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, ∀ U b c₅ : ℝ, MassAt G U b c₅

/-- The geometric count needed for Section 7. It concerns a single supported
configuration, with a bound uniform in the depth and the torus. -/
def ChargeLaw (d : Dim) :=
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M → ∀ c₅ ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, rangeOf G M G.k U S →
        CountAt G U b c₅ B

theorem gain_of_bounds (hu : 0 < U) (hr : 1 ≤ polaronR d U)
    (hs : 4*((M:ℝ)+4) ≤ S) (hm : 20 ≤ M)
    (ht : 0 < c₄) (ht' : c₄ ≤ 1/2)
    (hc : 2*c₄ ≤ unitPrice d b c) (hj : 2*c₄ ≤ c₆) (hg : 0 ≤ gapCost d U b m)
    (hv : available d D U) (hmass : MassLaw d) (hb : 0 < B)
    (ha : UniformFast S (a b c₅))
    (hcount : ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, rangeOf G M G.k U S →
      CountAt G U b c₅ B)
    (hchain : ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
      ∀ G : Layout d L, rangeOf G M G.k U S → Prescribed G →
        ChainBound G Z U (D.C/U) b c₄ c₅ (errorAt a G U b c₅))
    (hleaf : ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∀ Z : Potential d L, Applies D U Z → ∀ G : Layout d L, rangeOf G M k U S → Prescribed G →
        LeafBound G Z U b c₅ m c c₆ C (errorAt a G U b c₅) η) :
    Gain d U b m := by
  obtain ⟨s,hbase,ℓ,hgrow,hgrid⟩ := compatible_grid hm hs hr
  have hp := HubbardSurface.polaronR_pos d hu
  refine ⟨(c₄/B) / polaronR d U ^ 2, by positivity,
    fun k => ((C+1)*a b c₅ s k (ℓ k)) / polaronR d U ^ 2,?_,?_⟩
  · simpa using ((decay_on_grid ha hbase hgrow).const_mul (C+1)).div_const
      (polaronR d U ^ 2)
  intro k
  let p := c₄/B * min (gapCost d U b m) 1 - (C+1)*a b c₅ s k (ℓ k)
  have he : initial d U + c₄/B / polaronR d U ^ 2 * min (gapCost d U b m) 1 -
      (C+1)*a b c₅ s k (ℓ k) / polaronR d U ^ 2 =
      initial d U + p / polaronR d U ^ 2 := by unfold p; ring
  rw [he]
  apply test_of_sector hu hv
  intro η he
  obtain ⟨P,hP,hG⟩ := hgrid k
  refine ⟨P,hP,?_⟩
  filter_upwards [hleaf k η he] with L hl
  intro inst _ hd Z hZ h hh ψ hψ hn
  obtain ⟨G,hg',hpres,h₀,hk⟩ := hG L hd
  have hG' : rangeOf G M G.k U S := ⟨hg'.1,hg'.2.1,rfl,hg'.2.2.2⟩
  have bound := charge_aggregate hu ht ht' hc hj hg (hmass L G U b c₅) hb
    (hcount L G hG') (hl Z hZ G hg' hpres) (hchain L Z hZ G hG' hpres) hh hψ hn
  have hrate : errorAt a G U b c₅ = a b c₅ s k (ℓ k) := by
    unfold errorAt
    rw [h₀,hg'.2.2.1,hk]
  rwa [hrate] at bound

/-- It suffices to have the estimates for the one set of circuit constants
actually used. No comparison of error rates from different setups is needed. -/
def FixedConstruction (d : Dim) : Prop :=
  ∃ D : Setup, (∀ᶠ U : ℝ in atTop, available d D U) ∧
    ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ c c₆ : ℝ, 0 < c ∧ 0 < c₆ ∧
    ∃ a lim, ProductGrid.Chain d D a lim ∧ ProductGrid.Leaf d D a lim b₀ c c₆

lemma fixed_of_product (hcir : CircuitLaw d) (hl : ProductGrid.LeafLaw d) :
    FixedConstruction d := by
  obtain ⟨D,hD⟩ := available_of_circuit hcir
  obtain ⟨b₀,hb₀,c,c₆,hc,hj,h⟩ := hl
  exact ⟨D,hD,b₀,hb₀,c,c₆,hc,hj,h D⟩

lemma fixed_of_universal (hcir : CircuitLaw d) (hl : FromZero.LeafLaw d) :
    FixedConstruction d := fixed_of_product hcir (ProductGrid.specialize hl)

theorem gain_of_fixed (h : FixedConstruction d)
    (hmass : MassLaw d) (hcount : ChargeLaw d) : GainLaw d := by
  obtain ⟨D,hD,b₀,hb₀,c,c₆,hc,hj,a,lim,chain,leaf⟩ := h
  refine ⟨b₀,hb₀,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  obtain ⟨M,hm,cmax,hmax,hL⟩ := leaf b hb
  have hbp := hb.1
  have hprice : 0 < unitPrice d b c := by unfold unitPrice; positivity
  obtain ⟨c₄,ht,ht'⟩ := exists_between
    (lt_min (lt_min hmax (by norm_num : (0:ℝ) < 1/2))
      (lt_min (half_pos hprice) (half_pos hj)))
  rw [lt_min_iff,lt_min_iff,lt_min_iff] at ht'
  let c₅ := lim c₄
  have h₅ : c₅ ∈ Set.Ioc (0:ℝ) (lim c₄) := ⟨(chain.1 c₄ ht).1,le_rfl⟩
  have hex := ((eventually_ge_atTop (4*((M:ℝ)+4))).and
    ((chain.2 b hb' M hm c₄ ht c₅ h₅).and
      ((hL c₄ ⟨ht,ht'.1.1.le⟩ c₅ h₅).and (hcount b hb' M hm c₅ (chain.1 c₄ ht)))))
  obtain ⟨S,hs,⟨ha,hch⟩,⟨C,hC,hleaf⟩,B,hB,hcnt⟩ := hex.exists
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large d,hD,hch,hleaf,hcnt,
    critical_eventually d,initial_exists d] with U hu hr hv hch hl hcnt hcrit hi
  intro m hm'
  have hsup := scaled_contact hu hb' hcrit hm'
  have hg := contact_gap_nonneg hu hb' hcrit hm' hi
  exact gain_of_bounds hu hr hs hm ht ht'.1.2.le (by linarith [ht'.2.1] : 2*c₄ ≤ unitPrice d b c)
    (by linarith [ht'.2.2] : 2*c₄ ≤ c₆) hg hv hmass hB ha hcnt hch (hl _ hsup)

theorem gain_of_chain_leaf (hcir : CircuitLaw d) (hl : FromZero.LeafLaw d)
    (hmass : MassLaw d) (hcount : ChargeLaw d) : GainLaw d :=
  gain_of_fixed (fixed_of_universal hcir hl) hmass hcount

theorem energy_conclusions (hcir : lemma_2_1) (hl : proposition_6_1)
    (hmass : ∀ d, MassLaw d) (hcount : ∀ d, ChargeLaw d) :
    theorem_7_1 ∧ theorem_1_1 ∧ corollary_1_2 := by
  have he := main_of_gain fun d => gain_of_chain_leaf (hcir d) (hl d) (hmass d) (hcount d)
  exact ⟨printed_and_scaled he,he,corollary_from_line he⟩

end FromZero
