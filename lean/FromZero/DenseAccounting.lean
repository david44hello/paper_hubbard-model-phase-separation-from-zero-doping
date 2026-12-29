-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.EdgePayment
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

theorem dense_account (h : TrialData D₀ Z U m (p+η)) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hh : M ≤ torusSites d L) (hψ : ψ ∈ sectorH d L M)
    (hn : ‖ψ‖ = 1) (hq : affordable G D₀ U δ)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (u : Draw d G.q)
    (π : Law (Region d L)) (hi : ∀ I, 0 < π.weight I → NearDense G t r I)
    (T : ℝ) (ht : inside G t r = ∅ ∨ inside G t r = Finset.univ → T = 0)
    (he : let f := filled (voidSide G t u) (pureState (d := d) ψ hn)
          (inside G t r).Nonempty → (inside G t r)ᶜ.Nonempty →
          -p * π.mean (vol d (polaronR d U)) - η * volume d U L ≤
            π.mean (denseSide Z U m f) + T) :
    let f := filled (voidSide G t u) (pureState (d := d) ψ hn)
    0 ≤ π.mean (denseNet Z U m p f) + T + δ * pairs G U t ψ + η * volume d U L := by
  intro f
  have hu : 0 < U := by linarith only [D₀.hu,h.applies.1]
  by_cases ho : inside G t r = ∅ ∨ inside G t r = Finset.univ
  · have h₀ : π.mean (fun _ => 0) ≤
        π.mean (fun I => denseNet Z U m p f I + η * volume d U L) :=
      π.mean_le fun I hI => simple_net h hη f (hi I hI) ho
    rw [Law.mean_const,Law.mean_add,Law.mean_const] at h₀
    rw [ht ho]
    linarith only [h₀,mul_nonneg hδ (costs_nonneg G hu 0 0 t ψ).2.2]
  have hn₁ : (inside G t r).Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp ho).1
  have hn₂ : (inside G t r)ᶜ.Nonempty := by
    by_contra hh'
    exact ho (.inr (Finset.eq_univ_of_forall fun x =>
      Classical.byContradiction fun hx => hh' ⟨x,Finset.mem_compl.mpr hx⟩))
  have h₁ : π.mean (denseSide Z U m f) ≤ π.mean
      (fun I => denseNet Z U m p f I + -p * vol d (polaronR d U) I + δ * pairs G U t ψ) := by
    refine π.mean_le fun I hI => ?_
    have h₂ := edge_payment hh hψ hn hq hr hm u (hi I hI)
    dsimp only [denseSide,denseNet,f,vol,regionVol]
    linarith only [h₂]
  rw [Law.mean_add,Law.mean_add,Law.mean_scale,Law.mean_const] at h₁
  have h₂ := he hn₁ hn₂
  dsimp only [f] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end FromZero.Patch
