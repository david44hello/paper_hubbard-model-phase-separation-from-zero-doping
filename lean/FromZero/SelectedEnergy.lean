-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SelectedGrid
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels ScaleChoice
variable {d : Dim} {D : Setup} {U S b c c₆ c₄ c₅ C B m : ℝ} {M : ℕ} {a : Rate}

lemma selected_grid {q : ℕ} (hm : 20 ≤ M) (hs : 4*((M:ℝ)+4) ≤ S)
    (hw : Width d S U q) :
    ∃ s ∈ Set.Icc S (S+1), ∃ ℓ : ℕ → ℝ,
      (∀ k, s^(10^k : ℕ) ≤ ℓ k) ∧ ∀ k, ∃ P : ℕ, 0 < P ∧
      ∀ L : ℕ, ∀ [NeZero L], P ∣ L →
      ∃ G : Layout d L, rangeOf G M k U S ∧ Prescribed G ∧ G.q = q ∧
        G.scale U 0 = s ∧ G.scale U k = ℓ k := by
  let s := (q:ℝ) / polaronR d U
  have hS : 2 ≤ s := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) M] : 2 ≤ S) hw.2.1
  have hp : 0 < s := by linarith
  have ht : Multiples s (tower s) :=
    ⟨rfl,tower_pos hp,fun i => by rw [tower]; exact dvd_mul_right _ _,tower_growth hS⟩
  refine ⟨s,hw.2,widthAt s (tower s),tower_lower hS,fun k =>
    ⟨4*(tower s k*q),Nat.mul_pos (by decide) (Nat.mul_pos (tower_pos hp k) hw.1),?_⟩⟩
  intro L inst hL
  obtain ⟨G,hg,hpr,hq,_,_,he⟩ := ht.layout hm hs hw.2 hL
  exact ⟨G,hg,hpr,hq,by rw [he]; simp [widthAt,tower,s],he k⟩

theorem gain_of_bounds (hu : 0 < U) {q : ℕ} (hw : Width d S U q)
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
      ∀ Z : Potential d L, Applies D U Z → ∀ G : Layout d L, rangeOf G M k U S → Prescribed G → G.q = q →
        LeafBound G Z U b c₅ m c c₆ C (errorAt a G U b c₅) η) :
    Gain d U b m := by
  obtain ⟨s,hbase,ℓ,hgrow,hgrid⟩ := selected_grid hm hs hw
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
  obtain ⟨G,hg',hpres,hq,h₀,hk⟩ := hG L hd
  have hG' : rangeOf G M G.k U S := ⟨hg'.1,hg'.2.1,rfl,hg'.2.2.2⟩
  have bound := charge_aggregate hu ht ht' hc hj hg (hmass L G U b c₅) hb
    (hcount L G hG') (hl Z hZ G hg' hpres hq) (hchain L Z hZ G hG' hpres) hh hψ hn
  have hrate : errorAt a G U b c₅ = a b c₅ s k (ℓ k) := by
    unfold errorAt
    rw [h₀,hg'.2.2.1,hk]
  rwa [hrate] at bound

theorem gain_of_fixed (h : Estimates d (setupFor d))
    (hmass : MassLaw d) (hcount : ChargeLaw d) : GainLaw d := by
  obtain ⟨b₀,hb₀,c,c₆,hc,hj,a,lim,chain,C,hC,leaf⟩ := h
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
  obtain ⟨S,hs,⟨ha,hch⟩,hleaf,B,hB,hcnt⟩ := hex.exists
  filter_upwards [eventually_gt_atTop (0:ℝ),setup_available d,hch,ForWidths.pick hleaf,hcnt,
    critical_eventually d,initial_exists d] with U hu hv hch hl hcnt hcrit hi
  obtain ⟨q,hq,hl⟩ := hl
  intro m hm'
  have hsup := scaled_contact hu hb' hcrit hm'
  have hg := contact_gap_nonneg hu hb' hcrit hm' hi
  exact gain_of_bounds hu hq hs hm ht ht'.1.2.le (by linarith [ht'.2.1] : 2*c₄ ≤ unitPrice d b c)
    (by linarith [ht'.2.2] : 2*c₄ ≤ c₆) hg hv hmass hB ha hcnt hch (hl _ hsup)

end FromZero.Selected
