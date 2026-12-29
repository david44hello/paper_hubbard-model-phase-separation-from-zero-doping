-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HotSupport
public import FromZero.SurfaceHoles
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf ExactHubbard.Coherent WeakExchange.Absorb
variable {n k : ℕ} {R : Recorded d L n} {gauge : TJConf (V d L) → ℝ}
    {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c τ : ℝ}
    {a : V d L} {C₂ m δ : ℝ}

lemma cover_occupation {ι : Type} [Fintype ι] (Y : Heat.Family ι d L)
    {T : SetOfSites d L} (hc : T ⊆ corners d L G.q) :
    occupation d (T.biUnion (cube G.q)) Y ≤ ∑ z ∈ T, occupation d (enlarged d L G.q z) Y := by
  unfold occupation
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsub : holes η ∩ T.biUnion (cube G.q) ⊆
      T.biUnion (fun z => holes η ∩ enlarged d L G.q z) := by
    intro x hx
    obtain ⟨hh,hb⟩ := Finset.mem_inter.mp hx
    obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_inter.mpr
      ⟨hh,Outside.cube_subset_enlarged (hc hz) hx⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

def hotFactor (d : Dim) (C C₂ : ℝ) :=
  (1 + (11:ℝ)^d.toNat * (1 + max C (3 * (6:ℝ)^d.toNat * rhoStarConst d) / C₂)) *
    (2 * (5:ℝ)^d.toNat)

lemma hot_volume (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hR : (filled A (pureState (d := d) ψ hn)).RecordedBy R)
    (hG : IsLocalGauge (torusGraph d.toNat L) gauge)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hocc : ∀ z ∈ corners d L G.q, occupation d (enlarged d L G.q z) (family R gauge) ≤
      1 * Heat.fiveEnergy d (polaronR d U) G.q (family R gauge) z +
        C * ((G.q:ℝ)/polaronR d U)^d.toNat * nsq (family R gauge)) :
    let Y := family R gauge
    let Z := Heat.hotZone d L G.q G.M (polaronR d U) C₂ (phase G t) Y r
    (filled A (pureState (d := d) ψ hn)).avg (localVacancies (Z.biUnion (cube G.q))) ≤
      hotFactor d C C₂ * hotPrice G t r U C₂ Y +
        (5:ℝ)^d.toNat * (4 * avg (d := d) ψ (selected (collar G t))) := by
  intro Y Z
  have he : G.scale U 0 = (G.q:ℝ)/polaronR d U := by simp [Layout.scale,Layout.sideAt,G.base]
  have hsum := Heat.sum_hotZone_occupation_enlarged_le
    (show (0:ℝ) ≤ 1 by norm_num) G.grid (J := exchangeJ U)
    (div_pos (by norm_num) hu) h₂
    (show polaronR d U = polaronR d (4/exchangeJ U) by rw [show 4/exchangeJ U = U from exchange_of_inverse U])
    (HubbardSurface.polaronR_pos d hu) hr hm (u := phase G t) (f := Y) (bandExtra_nn hk hψ t)
    (by rw [← he]; exact fun _ ha hx hy => register_cap hu hg hb ht hk hψ hs hn hR hG hr hm ⟨ha,hx,hy⟩)
    hocc
  have hz : Z ⊆ corners d L G.q := hot_corners t r _ _ Y
  have hv : occupation d (Z.biUnion (cube G.q)) Y =
      (filled A (pureState (d := d) ψ hn)).avg (localVacancies (Z.biUnion (cube G.q))) := by
    rw [← occupation_register]
    exact register_occupation hR hG _
  rw [← hv]
  refine ((cover_occupation Y (G := G) hz).trans hsum).trans
    (add_le_add (le_of_eq ?_) (bandExtra_sum hk hψ hz t))
  unfold hotPrice hotFactor
  rw [← mul_assoc _ (1 / _),mul_assoc _ (2 * _),one_div,mul_inv_cancel₀ (by positivity),mul_one]

end FromZero.Patch
