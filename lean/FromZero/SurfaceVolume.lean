-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HotVolume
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

def bandSize (G : Layout d L) (U : ℝ) :=
  24 * (rhoStarConst d * G.scale U 0 ^ d.toNat) * ((2*G.M+1:ℕ):ℝ)^d.toNat

lemma boundary_mass (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    let B := (boundaryCubes G t r).biUnion (cube G.q)
    expect (localVacancies (d := d) B + localDoublons B) ψ ≤
      bandSize G U * avg (d := d) ψ (P G U t) + 4 * avg (d := d) ψ (selected (collar G t)) := by
  intro B
  have hc := surface_card hu hr hm hn t
  have hρ := Sec1.rhoStarConst_pos d
  have hq := unit_volume_pos G hu 0
  have he := mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ 24 * (rhoStarConst d * G.scale U 0 ^ d.toNat))
  rw [← mul_assoc (24 * _) _ (avg _ _)] at he
  rw [defect_expect]
  refine le_trans ?_ (add_le_add he le_rfl)
  rw [← Clean.avg_times,← avg_constant hn (24 * _ * _),← Clean.avg_plus]
  exact Clean.avg_mono_on fun X hx =>
    boundary_defects hu hg hb ht (fun h => hx (hs X h))
      (charge_allowed hk (by_contra fun h => hx (hψ X h))).1 hr hm

lemma vacancy_union (A B : SetOfSites d L) (f : Ensemble d L) :
    f.avg (localVacancies (A ∪ B)) ≤ f.avg (localVacancies A) + f.avg (localVacancies B) := by
  simp only [localVacancies,avg_sum]
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Join.avg_empty _ _)

lemma vacancy_upper (A B : SetOfSites d L) (hn : ‖ψ‖ = 1) :
    (filled A (pureState (d := d) ψ hn)).avg (localVacancies B) ≤
    expect (localVacancies (d := d) B + localDoublons B) ψ := by
  refine (filled_vacancies _ _ _).trans ?_
  rw [← pure_avg hn,avg_plus]
  refine le_add_of_nonneg_right ?_
  rw [localDoublons,avg_sum]
  exact Finset.sum_nonneg fun x _ => Join.avg_double _ _

lemma surfaces (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (A : SetOfSites d L) :
    let T := boundaryCubes G t r ∪ surfaceCubes d G.q (voidCore G t)
    (filled A (pureState (d := d) ψ hn)).avg (localVacancies (T.biUnion (cube G.q))) ≤
      bandSize G U * avg (d := d) ψ (P G U t) + 8 * avg (d := d) ψ (selected (collar G t)) +
      2 * G.scale U 0 ^ (d.toNat+2) * avg (d := d) ψ (Jcost G U b c t) := by
  intro T
  have hv := defect_avg hu hk hψ hs (I := (surfaceCubes d G.q (voidCore G t)).biUnion (cube G.q))
    (fun _ hx => near_void_surface hg.2.2.1 hx)
  have hd := boundary_mass hu hg hb ht hk hψ hs hn hr hm
  unfold T
  rw [Finset.union_biUnion]
  refine (vacancy_union _ _ _).trans ((add_le_add
    ((vacancy_upper _ _ hn).trans hd) ((vacancy_upper _ _ hn).trans hv)).trans_eq ?_)
  ring

end FromZero.Patch
