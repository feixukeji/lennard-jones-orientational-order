import Order.RootEntries
import Order.TreeTail

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete

def treeCharge (V : Finset Lattice) (z : Patch) (i : Lattice) :=
  W₁ z i + ∑ j ∈ V, (W₂ z i j + ∑ k ∈ V, W₃ z i j k)

private def markSum (V : Finset Lattice) (z : Patch) (n : ℕ) (F : (Fin n → Plane) → ℝ) :=
  ∑ x : Fin n → V, F ((fun i : V => z i) ∘ x)

private lemma markSum_cons (V : Finset Lattice) (z : Patch) (n : ℕ)
    (F : (Fin (n+1) → Plane) → ℝ) :
    markSum V z (n+1) F = ∑ i ∈ V, markSum V z n (fun y => F (Fin.cons (z i) y)) := by
  unfold markSum
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)), Fintype.sum_prod_type,
    ← sum_attach V]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  exact congrArg F (Fin.comp_cons (fun j : V => z j) i x)

private lemma markSum_zero (V : Finset Lattice) (z : Patch) (F : (Fin 0 → Plane) → ℝ) :
    markSum V z 0 F = F ![] := by
  rw [markSum, Fintype.sum_unique]
  exact congrArg F (Subsingleton.elim _ _)

private def tailWeight (t : ℝ) (n : ℕ) (x : Fin (n+1) → Plane) :=
  if t ≤ 4*(1+‖x 0‖) then anchored x else 0

private lemma charge_sum (V : Finset Lattice) (z : Patch) (t : ℝ) :
    (∑ i ∈ V, if t ≤ 4*(1+‖z i‖) then treeCharge V z i else 0) =
      markSum V z (0+1) (tailWeight t 0) +
      (markSum V z (1+1) (tailWeight t 1) + markSum V z (2+1) (tailWeight t 2)) := by
  simp only [markSum_cons V z 2, markSum_cons V z 1, markSum_cons V z 0, markSum_zero,
    tailWeight, Fin.cons_zero]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : t ≤ 4*(1+‖z i‖)
  · simp only [hi, ↓reduceIte, treeCharge, sum_add_distrib]
    rfl
  · simp [hi]

private lemma marks_bound {η : ℝ} (h : 0 < η) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Finset Lattice) (z : Patch), Apart η z V →
      ∀ t : ℝ, 0 < t → markSum V z (r+1) (tailWeight t r) ≤ C*V.card*(t^6)⁻¹ := by
  obtain ⟨C,hC,bound⟩ := tree_tail h r
  refine ⟨C,hC,fun V z sep t ht => ?_⟩
  have a := bound (fun i : V => z i)
    (fun i j ne => sep i i.property j j.property (fun e => ne (Subtype.ext e))) t ht
  rw [Fintype.card_coe] at a
  exact a

theorem tree_charge {η B : ℝ} (h : 0 < η) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, let V := offsets (B*2^k)
      ∀ z : Patch, Apart η z V →
        (∑ i ∈ V, if (2:ℝ)^k ≤ 4*(1+‖z i‖) then treeCharge V z i else 0) ≤
          C*(1/16:ℝ)^k := by
  obtain ⟨C₁,h₁,a⟩ := marks_bound h 0
  obtain ⟨C₂,h₂,b⟩ := marks_bound h 1
  obtain ⟨C₃,h₃,c⟩ := marks_bound h 2
  let D := C₁ + (C₂ + C₃)
  have hd : 0 ≤ D := by unfold D; linarith
  refine ⟨max 1 (D*(4*B+3)^2), le_max_left _ _, ?_⟩
  intro k V z sep
  let t := (2:ℝ)^k
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have pos := zero_lt_one.trans_le ht
  have size : (V.card:ℝ) ≤ (4*B+3)^2 * t^2 := offsets_count hb ht
  rw [charge_sum]
  refine (add_le_add (a V z sep t pos) (add_le_add (b V z sep t pos) (c V z sep t pos))).trans ?_
  calc
    _ = D * V.card * (t^6)⁻¹ := by unfold D; ring
    _ ≤ D * ((4*B+3)^2 * t^2) * (t^6)⁻¹ := by gcongr
    _ = D * (4*B+3)^2 * (1/16:ℝ)^k := by
      rw [show (1/16:ℝ)^k = t⁻¹^4 by
        unfold t
        rw [inv_pow, ← pow_mul, mul_comm k, pow_mul, ← inv_pow]; norm_num]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Orient.Vib
