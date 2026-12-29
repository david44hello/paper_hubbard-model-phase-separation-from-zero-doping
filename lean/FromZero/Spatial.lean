-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MainClaims
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {q h : ℕ} {U ν ε ℓ : ℝ} {ρ : Op d L}

lemma test_range (hg : IsHubbardGround d L U h ρ) (P : ℝ → Prop) (x : V d L) :
    test (d := d) ρ P q x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun X _ => ?_,?_⟩
  · split <;> [exact basisProb_nonneg hg.1 X; exact le_rfl]
  · refine le_trans ?_ (sum_basisProb_eq_one hg.2.1).le
    refine Finset.sum_le_sum fun X _ => ?_
    split <;> [exact le_rfl; exact basisProb_nonneg hg.1 X]

lemma proportion_range (hg : IsHubbardGround d L U h ρ) (P : ℝ → Prop)
    {O : SetOfSites d L} (ho : O.Nonempty) (z : V d L) :
    proportion (d := d) ρ P q O z ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < (O.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ho
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ =>
    (test_range (q := q) hg P (x+z)).1) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  simpa using Finset.sum_le_sum (s := O) (fun x _ => (test_range (q := q) hg P (x+z)).2)

lemma test_mixture {n : ℕ} (w : Fin n → ℝ) (φ : Fin n → Vec d L)
    (P : ℝ → Prop) (x : V d L) :
    test (d := d) (∑ i, (w i : ℂ) • pureOp (φ i)) P q x =
      ∑ i, w i * test (d := d) (pureOp (φ i)) P q x := by
  unfold test
  simp_rw [basis_mixture,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  split <;> simp

def totalTest (ρ : Op d L) (P : ℝ → Prop) (q : ℕ) :=
  ∑ x : V d L, test (d := d) ρ P q x

lemma mixed_total {P : ℝ → Prop} {c : ℝ}
    (hg : IsHubbardGround d L U h ρ)
    (hp : ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ → totalTest (d := d) (pureOp ψ) P q ≤ c) :
    totalTest (d := d) ρ P q ≤ c := by
  obtain ⟨n,w,φ,hw,hs,hφ,rfl⟩ := ground_state_mixture _ _ ρ hg
  unfold totalTest
  simp_rw [test_mixture (d := d)]
  rw [Finset.sum_comm]
  have hm := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hp (φ i) (hφ i)) (hw i))
  rw [← Finset.sum_mul,hs,one_mul] at hm
  simpa only [totalTest, ← Finset.mul_sum] using hm

lemma mixed_total_lower {P : ℝ → Prop} {c : ℝ}
    (hg : IsHubbardGround d L U h ρ)
    (hp : ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ → c ≤ totalTest (d := d) (pureOp ψ) P q) :
    c ≤ totalTest (d := d) ρ P q := by
  obtain ⟨n,w,φ,hw,hs,hφ,rfl⟩ := ground_state_mixture _ _ ρ hg
  unfold totalTest
  simp_rw [test_mixture (d := d)]
  rw [Finset.sum_comm]
  have hm := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hp (φ i) (hφ i)) (hw i))
  rw [← Finset.sum_mul,hs,one_mul] at hm
  simpa only [totalTest, ← Finset.mul_sum] using hm

/-- The sum over all translations of a grid average equals the sum over all origins. -/
lemma total_translations (P : ℝ → Prop) {O : SetOfSites d L} (ho : O.Nonempty) :
    ∑ z, proportion (d := d) ρ P q O z = totalTest (d := d) ρ P q := by
  have hp : 0 < (O.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ho
  let F := test (d := d) ρ P q
  have shift (x : V d L) : (∑ z, F (x+z)) = ∑ z, F z := Equiv.sum_comp (Equiv.addLeft x) F
  change (∑ z, (∑ x ∈ O, F (x+z)) / O.card) = ∑ z, F z
  rw [← Finset.sum_div,Finset.sum_comm]
  simp only [shift, Finset.sum_const,nsmul_eq_mul]
  field_simp

def priceWeight (ε : ℝ) := ε / (ε+1)

/-- A small bad fraction and a large rich fraction are needed simultaneously.
Weighting the rich test by ε/(ε+1) permits one choice for the whole state. -/
lemma joint_translation {P Q : ℝ → Prop} {b : ℝ}
    (he : 0 < ε) (hb : 0 ≤ b) (hg : IsHubbardGround d L U h ρ)
    (hp : totalTest (d := d) ρ P q ≤ (Fintype.card (V d L):ℝ) * (priceWeight ε * ε/2))
    (hq : (Fintype.card (V d L):ℝ) * (b-ε/2) ≤ totalTest (d := d) ρ Q q)
    {O : SetOfSites d L} (ho : O.Nonempty) :
    ∃ z, proportion (d := d) ρ P q O z ≤ ε ∧ b-ε ≤ proportion (d := d) ρ Q q O z := by
  let t := priceWeight ε
  have ht : 0 < t := div_pos he (by positivity)
  have bound : t * (ε+1) = ε := div_mul_cancel₀ _ (by positivity)
  let f := proportion (d := d) ρ P q O
  let g := proportion (d := d) ρ Q q O
  have hit : ∃ z, f z - t*g z ≤ t*(ε-b) := by
    by_contra! hbad
    have hs := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (V d L)))
      Finset.univ_nonempty fun z _ => hbad z
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, f, g, total_translations _ ho] at hs
    change _ ≤ _ * (t * ε / 2) at hp
    linarith only [hs,hp,mul_le_mul_of_nonneg_left hq ht.le]
  obtain ⟨z,hz⟩ := hit
  refine ⟨z,?_,?_⟩
  · have hgz : g z ≤ 1 := (proportion_range hg Q ho z).2
    change f z ≤ ε
    linarith only [hz, bound, mul_nonneg ht.le hb, mul_le_mul_of_nonneg_left hgz ht.le]
  · have hfz : 0 ≤ f z := (proportion_range hg P ho z).1
    change b-ε ≤ g z
    apply le_of_mul_le_mul_left _ ht
    linarith only [hz,hfz]

/-- Open spatial input. It concerns origin sums in a pure state before selecting a grid. -/
def OriginLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ U ≥ U₀, ∀ t ≥ t₀, ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧
      ℓ * polaronR d U = q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
        ∀ h ≤ torusSites d L, holeDensity d L h ≤ (1-ν) * critical d U →
        ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
          (sectorH d L h) ψ →
        let a := rhoStarConst d * ℓ ^ d.toNat
        let N := (Fintype.card (V d L) : ℝ)
        let b := h / (3 * critical d U * (torusSites d L : ℝ))
        totalTest (d := d) (pureOp ψ) (bad ν ε a) q ≤ N * (priceWeight ε * ε/2) ∧
        N * (b-ε/2) ≤ totalTest (d := d) (pureOp ψ) (rich ν a) q

theorem cubes_of_origins (h : OriginLaw d) : CubeLaw d := by
  intro ν hn hn'
  obtain ⟨U₀,hu,h₀⟩ := h ν hn hn'
  refine ⟨U₀,hu,fun ε he => ?_⟩
  obtain ⟨t₀,ht,ht'⟩ := h₀ ε he
  refine ⟨t₀,ht,fun U hU t hT => ?_⟩
  obtain ⟨ℓ,hl,q,hq,hR,hL⟩ := ht' U hU t hT
  refine ⟨ℓ,hl,q,hq,hR,?_⟩
  filter_upwards [hL] with L hs
  intro inst hev hqL k hk hd ρ hg O ho
  have hp := hs hev hqL k hk hd
  have hcrit : 0 < critical d U :=
    mul_pos (Sec1.rhoStarConst_pos d) (Real.rpow_pos_of_pos
      (HubbardSurface.polaronR_pos d (hu.trans_le hU)) _)
  exact joint_translation he (by positivity) hg
    (mixed_total hg fun ψ hψ => (hp ψ hψ).1)
    (mixed_total_lower hg fun ψ hψ => (hp ψ hψ).2) ho.1

theorem spatial_conclusion (h : ∀ d, OriginLaw d) : theorem_1_3 := fun d => cubes_of_origins (h d)

end FromZero
