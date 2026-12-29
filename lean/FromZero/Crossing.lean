-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RadiusTarget
public import FromZero.Signed
public import FromZero.SupportNear
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

variable {A : SetOfSites d L} {y : V d L}

def cuts (A I : SetOfSites d L) :=
  ∀ u v, (torusGraph d.toNat L).Adj u v → (u ∈ I ↔ v ∈ I) ∨ u ∈ A ∧ v ∈ A

lemma zero_separation (hx : x ∈ A) : separation A x = 0 := by
  have h := separation_le hx x
  rw [distance_self (d := d)] at h
  exact le_antisymm h (separation_nn A x)

lemma cut_modulus (h : cuts A I) (u v : V d L) (hadj : (torusGraph d.toNat L).Adj u v) :
    |(if u ∈ I then separation A u else 0) -
      (if v ∈ I then separation A v else 0)| ≤ 1 := by
  rcases h u v hadj with he|⟨hu,hv⟩
  · have h₁ := separation_lip A u v
    have h₂ := separation_lip A v u
    rw [distance_comm (d := d) v u] at h₂
    have h₃ := distance_le_one_of_adj hadj
    simp only [he]
    split
    · rw [abs_le]
      constructor <;> linarith only [h₁,h₂,h₃]
    norm_num
  simp [zero_separation hu,zero_separation hv]

lemma crossing_distance (h : cuts A I) (hx : x ∈ I) (hy : y ∉ I) :
    A.Nonempty ∧ separation A x ≤ (d.toNat:ℝ) * distance (d := d) x y := by
  constructor
  · by_contra hn
    let f := fun z : V d L => fun _ : Unit => if z ∈ I then (1:ℝ) else 0
    have hc : ∀ u v, (torusGraph d.toNat L).Adj u v → (∑ i, |f u i - f v i|) ≤ 0 := by
      intro u v huv
      have he := (h u v huv).resolve_right (fun h' => hn ⟨u,h'.1⟩)
      simp [f,he]
    have hh := sum_abs_sub_le_distance_mul_of_adj f le_rfl hc x y
    norm_num [f,hx,hy] at hh
  let f := fun z : V d L => fun _ : Unit => if z ∈ I then separation A z else 0
  have hh := sum_abs_sub_le_distance_mul_of_adj f zero_le_one
    (fun u v huv => by simpa [f] using cut_modulus h u v huv) x y
  simpa [f,hx,hy,abs_of_nonneg (separation_nn A x)] using hh

def crossFactor (d : Dim) : ℝ := 2 * 3^(d.toNat+1)

lemma crossFactor_pos (d : Dim) : 0 < crossFactor d := by unfold crossFactor; positivity

lemma pair_crosses (h : cuts A I) (hx : x ∈ I) (hy : y ∉ I) :
    1 ≤ crossFactor d * (surfaceSeeds A (fun _ => 0)).pair x y := by
  obtain ⟨hne,hd⟩ := crossing_distance h hx hy
  have hv := distance_nonneg (d := d) x y
  have h₀ := separation_nn A x
  have h₁ : 1/3 ≤ (1 + distance (d := d) x y) / (1 + separation A x) := by
    rw [le_div_iff₀ (by positivity)]
    have hdim : (d.toNat:ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
    linarith only [hd,mul_le_mul_of_nonneg_right hdim hv]
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/3:ℝ)) h₁ (d.toNat+1)
  have h₃ := le_min (pow_le_one₀ (by norm_num) (by norm_num : (1/3:ℝ) ≤ 1)) h₂
  simp only [surfaceSeeds,hne,ite_true,pairCut]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 1/2)) (crossFactor_pos d).le)
  unfold crossFactor
  rw [one_div_pow]
  exact le_of_eq (by field_simp)

end FromZero.Leaf
