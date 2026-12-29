-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PadEnergy
public import FromZero.GridTransfer
import FixedU.RotationCovariant
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {h : ℕ} {ψ : Vec d L} {t : V d L}
    {g : Occupation d L → ℝ}

private lemma pull_basisProb {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ ι) (γ : Finset ι → ℝ)
    (hγ : ∀ X, γ X * γ X = 1) (χ : Fock ι) (X : Finset ι) :
    basisProb (pureOp (Spin.pull e γ χ)) X =
      basisProb (pureOp χ) (X.map e.toEmbedding) := by
  have hs : ‖(γ X : ℂ)‖ ^ 2 = 1 := by
    calc
      ‖(γ X : ℂ)‖ ^ 2 = |γ X| ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      _ = (γ X) ^ 2 := sq_abs (γ X)
      _ = 1 := by simpa only [pow_two] using hγ X
  simp only [pure_prob, Spin.pull_apply, norm_mul, mul_pow, hs, one_mul]

private lemma missing_shift_cube (q : ℕ) (z : V d L) (X : Occupation d L) :
    missing (d := d) (cube q (t + z))
        (X.map (Spin.shiftO (d := d) t).toEmbedding) =
      missing (d := d) (cube q z) X := by
  classical
  let e : V d L ≃ V d L :=
    { toFun := fun x => t + x
      invFun := fun x => -t + x
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have hmem (x : V d L) :
      t + x ∈ cube q (t + z) ↔ x ∈ cube q z := by
    simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.add_apply, add_sub_add_left_eq_sub]
  have hcube : (cube q z).map e.toEmbedding = cube q (t + z) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact (hmem x).2 hx
    · intro hy
      refine Finset.mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      apply (hmem (e.symm y)).1
      change e (e.symm y) ∈ cube q (t + z)
      simpa only [Equiv.apply_symm_apply] using hy
  have hcard : (cube q (t + z)).card = (cube q z).card := by
    rw [← hcube, Finset.card_map]
  have hshift (p : V d L × Fin 2) :
      ((Spin.shiftO (d := d) t) p).1 = t + p.1 := rfl
  have hfilter :
      (X.map (Spin.shiftO (d := d) t).toEmbedding).filter
          (fun p => p.1 ∈ cube q (t + z)) =
        (X.filter (fun p => p.1 ∈ cube q z)).map
          (Spin.shiftO (d := d) t).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      change ((Spin.shiftO (d := d) t) a).1 ∈ cube q (t + z) at hc
      rw [hshift] at hc
      exact (hmem a.1).1 hc
    · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      change ((Spin.shiftO (d := d) t) a).1 ∈ cube q (t + z)
      rw [hshift]
      exact (hmem a.1).2 hc
  unfold missing
  rw [hcard, hfilter, Finset.card_map]

theorem test_translate (hg : Spin.shiftSigns (d := d) t g) (ψ : Vec d L) (P : ℝ → Prop)
    (q : ℕ) (z : V d L) :
    test (d := d) (pureOp (Spin.pull (Spin.shiftO (d := d) t) g ψ)) P q z =
      test (d := d) (pureOp ψ) P q (t+z) := by
  classical
  unfold test
  let e : Occupation d L ≃ Occupation d L :=
    (Spin.shiftO (d := d) t).finsetCongr
  rw [← e.sum_comp (fun X : Occupation d L =>
    if P (missing (d := d) (cube q (t + z)) X) then
      basisProb (pureOp ψ) X else 0)]
  apply Finset.sum_congr rfl
  intro X _
  change
    (if P (missing (d := d) (cube q z) X) then
      basisProb (pureOp (Spin.pull (Spin.shiftO (d := d) t) g ψ)) X else 0) =
    (if P (missing (d := d) (cube q (t + z))
        (X.map (Spin.shiftO (d := d) t).toEmbedding)) then
      basisProb (pureOp ψ) (X.map (Spin.shiftO (d := d) t).toEmbedding) else 0)
  rw [missing_shift_cube (t := t) q z X,
    pull_basisProb (Spin.shiftO (d := d) t) g hg.1 ψ X]

private lemma shift_mem_sectorH
    (t : V d L) (g : Occupation d L → ℝ)
    (n : ℕ) (χ : Vec d L) (hχ : χ ∈ sectorH d L n) :
    Spin.pull (Spin.shiftO (d := d) t) g χ ∈ sectorH d L n := by
  intro X hX
  have hzero : χ (X.map (Spin.shiftO (d := d) t).toEmbedding) = 0 :=
    hχ _ (by simpa only [Finset.card_map] using hX)
  simp only [Spin.pull_apply, hzero, mul_zero]

private lemma shift_doubleOp_transport
    (t : V d L) (g : Occupation d L → ℝ) (x : V d L) :
    Spin.Transports (Spin.shiftO (d := d) t) g
      (doubleOp x) (doubleOp (t + x)) := by
  classical
  intro χ
  ext X
  have hm (σ : Fin 2) :
      (t + x, σ) ∈ X.map (Spin.shiftO (d := d) t).toEmbedding ↔
        (x, σ) ∈ X := by
    constructor
    · intro hx
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hx
      have he' : (Spin.shiftO (d := d) t) a =
          (Spin.shiftO (d := d) t) (x, σ) := he
      have ha' : a = (x, σ) :=
        (Spin.shiftO (d := d) t).injective he'
      simpa only [ha'] using ha
    · intro hx
      exact Finset.mem_map.mpr ⟨(x, σ), hx, rfl⟩
  simp only [HPad.doubleOp_apply_gen, Spin.pull_apply, hm]
  split_ifs <;> simp

private lemma shift_sum_doubleOp_transport
    (t : V d L) (g : Occupation d L → ℝ) :
    Spin.Transports (Spin.shiftO (d := d) t) g
      (∑ x : V d L, doubleOp x) (∑ x : V d L, doubleOp x) := by
  classical
  have hs :
      (∑ x : V d L, doubleOp (t + x)) =
        ∑ x : V d L, doubleOp x :=
    Equiv.sum_comp (Equiv.addLeft t) (fun x : V d L => doubleOp x)
  have ht := Spin.Transports.sumOn Finset.univ
    (fun x : V d L => doubleOp x)
    (fun x : V d L => doubleOp (t + x))
    (fun x => shift_doubleOp_transport t g x)
  rw [hs] at ht
  exact ht

private lemma moving_hubbard_decomposition (U : ℝ) :
    hubbardModelOp (torusGraph d.toNat L) U =
      hoppingOp (torusGraph d.toNat L) +
        (U : ℂ) • ∑ x : V d L, doubleOp x := rfl

private lemma shift_hubbard_transport
    (hg : Spin.shiftSigns (d := d) t g) (U : ℝ) :
    Spin.Transports (Spin.shiftO (d := d) t) g
      (hubbardModelOp (torusGraph d.toNat L) U)
      (hubbardModelOp (torusGraph d.toNat L) U) := by
  have hcov := (BeforeCut.covariant_hops (d := d) (L := L)).total t hg
  have hK : Spin.Transports (Spin.shiftO (d := d) t) g
      (hoppingOp (torusGraph d.toNat L))
      (hoppingOp (torusGraph d.toNat L)) := by
    simpa only [all_hops] using hcov
  rw [moving_hubbard_decomposition]
  exact hK.add ((shift_sum_doubleOp_transport t g).smul (U : ℂ))

private lemma shift_hubbard_properties
    (hg : Spin.shiftSigns (d := d) t g) (U : ℝ) :
    (∀ (n : ℕ) (χ : Vec d L), χ ∈ sectorH d L n →
      Spin.pull (Spin.shiftO (d := d) t) g χ ∈ sectorH d L n) ∧
    Spin.Transports (Spin.shiftO (d := d) t) g
      (hubbardModelOp (torusGraph d.toNat L) U)
      (hubbardModelOp (torusGraph d.toNat L) U) := by
  exact ⟨shift_mem_sectorH t g, shift_hubbard_transport hg U⟩

theorem uniform_cost_translate (hg : Spin.shiftSigns (d := d) t g)
    {Z : Potential d L} {Y : RotationAt d L} {U C : ℝ} {k : ℕ}
    (hy : Realization (d := d) Y Z U C k) (hψ : ψ ∈ sectorH d L h) :
    let φ := Spin.pull (Spin.shiftO (d := d) t) g ψ
    φ ∈ sectorH d L h ∧ ‖φ‖ = ‖ψ‖ ∧
      grandCost Z U h (Y φ) = grandCost Z U h (Y ψ) := by
  obtain ⟨hs, hH⟩ := shift_hubbard_properties hg U
  have hn : ‖Spin.pull (Spin.shiftO (d := d) t) g ψ‖ = ‖ψ‖ :=
    Spin.pull_norm hg ψ
  have he :
      expect (hubbardModelOp (torusGraph d.toNat L) U)
          (Spin.pull (Spin.shiftO (d := d) t) g ψ) =
        expect (hubbardModelOp (torusGraph d.toNat L) U) ψ :=
    Spin.Transports.eval hg hH ψ
  dsimp only
  refine ⟨hs h ψ hψ, hn, ?_⟩
  simp only [grandCost, realization_expect hy, Y.norm_map, hn, he]

end FromZero
