-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DrawAverage
public import FromZero.FilledSector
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

open Labels Leaf Restore Coherent
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η m p : ℝ} {M h : ℕ}
    {I : SetOfSites d L} {u : Draw d G.q} {n : ℕ} {P₀ : Recorded d L n}

lemma edge_in_gap {A : Region d L} (h : Gap (d := d) I A) :
    edgeLayer (d := d) I ⊆ expandTwo (d := d) (I ∪ A)ᶜ := by
  intro x hx
  obtain ⟨hx,y,hy,hy'⟩ := Finset.mem_filter.mp hx
  have he {a b : V d L} (ha : a ∈ I) (hb : b ∉ I)
      (hab : (torusGraph d.toNat L).Adj a b) : b ∈ (I ∪ A)ᶜ := by
    simp only [Finset.mem_compl,Finset.mem_union,not_or]
    exact ⟨hb,fun hh => h.space a ha b hh hab⟩
  have near {a : V d L} (ha : a ∉ I) (hxa : (torusGraph d.toNat L).Adj x a) :
      x ∈ expandTwo (d := d) (I ∪ A)ᶜ :=
    Finset.mem_biUnion.mpr ⟨a,he hx ha hxa,Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (by simpa using hxa.symm))⟩
  rcases hy' with ha|⟨z,hxz,hzy⟩
  · exact near hy ha
  by_cases hz : z ∈ I
  · refine Finset.mem_biUnion.mpr ⟨y,he hz hy hzy,Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,?_,?_⟩))⟩
    · simpa using hzy.symm
    · simpa using hxz.symm
  exact near hz hxz


lemma edge_payment (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hq : affordable G D₀ U δ)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (u : Draw d G.q) (hi : NearDense G t r I) :
    chargeEdge U (filled (voidSide G t u) (pureState (d := d) ψ hn)) I ≤
      δ * pairs G U t ψ := by
  have hs := (edge_in_gap (void_gap hi hr u)).trans (gap_extended hi hr hm u)
  refine le_trans ?_ (pay_double hh hψ hn hq (voidSide G t u))
  unfold chargeEdge
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [localDoublons,localDoublons,avg_sum,avg_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => Join.avg_double _ _)

def denseNet (Z : Potential d L) (U m p : ℝ) (f : Ensemble d L) (I : Region d L) :=
  box Z U m f I + p * regionVol (d := d) U I

lemma empty_box (hz : Z.good U C ε r) (f : Ensemble d L) (m : ℝ) :
    box Z U m f ∅ = 0 := by
  simp [box,empty_term hz f]

lemma simple_net (h : TrialData D₀ Z U m (p+η)) (hη : 0 ≤ η)
    (f : Ensemble d L) (hi : NearDense G t r I)
    (ho : inside G t r = ∅ ∨ inside G t r = Finset.univ) :
    0 ≤ denseNet Z U m p f I + η * volume d U L := by
  have hu : 0 < U := by linarith only [D₀.hu,h.applies.1]
  rcases ho with ho|ho
  · have he : I = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨_,y,hy,_⟩ := Finset.mem_filter.mp (hi.1 hx)
      simp [ho] at hy
    simp only [denseNet,he,empty_box h.applies.2.2.1,regionVol,Finset.card_empty,
      Nat.cast_zero,zero_div,mul_zero,zero_add]
    exact mul_nonneg hη (volume_pos d L hu).le
  have he : I = Finset.univ := Finset.eq_univ_of_forall fun x => by
    by_contra hn
    obtain ⟨_,y,hy,_⟩ := Finset.mem_filter.mp (hi.2 (Finset.mem_compl.mpr hn))
    simp [ho] at hy
  rw [denseNet,he,show regionVol (d := d) U (L := L) Finset.univ = volume d U L from
    GlueAverage.vol_univ d L _]
  linarith only [h.floor f]

end FromZero.Patch
