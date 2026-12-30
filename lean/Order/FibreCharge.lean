import Order.ChargeMoment

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete FinVol

theorem fibre_charge {N M : ℕ} {B : ℝ} (hb : 1 ≤ B)
    (p : Fin N → Sites M) (V : Finset (Sites M)) (count : V.card ≤ N)
    (u : Fin N → ℝ) (W : Field M) {k : ℕ} (hm : 0 < M)
    (h : ∀ i ∈ V, ∀ b ∈ listSites B k, ∃ j, p j = translation hm b i ∧
      ‖W (translation hm b i)‖^2 ≤ 2*(u j)^2) :
    ∃ (T : Sites M → ℝ) (F : Fin N → ℝ),
      (∀ i ∈ V, 0 ≤ T i ∧ ∀ b ∈ listSites B k, ‖W (translation hm b i)‖ ≤ T i) ∧
      (∀ j, 0 ≤ F j) ∧ (∑ j, F j ≤ incidenceCost B*N) ∧
      (∀ j, F j ≤ incidenceCost B*4^k) ∧
      (∑ i ∈ V, (T i)^2) ≤ 2*∑ j, F j*(u j)^2 := by
  have ne : (listSites B k).Nonempty := ⟨0,mem_insert_self ..⟩
  choose b mb largest using fun i : Sites M =>
    (listSites B k).exists_max_image (fun w => ‖W (translation hm w i)‖) ne
  let T (i : Sites M) := ‖W (translation hm (b i) i)‖
  -- Only roots in V need a coordinate, so this also covers an empty index type.
  choose c hc hu using fun i : ↥V => h i.val i.property (b i.val) (mb i.val)
  let A (j : Fin N) := V.attach.filter fun i => c i = j
  let F (j : Fin N) := ((A j).card : ℝ)
  have grouped (g : Fin N → ℝ) :
      (∑ j, F j * g j) = ∑ i ∈ V.attach, g (c i) := by
    simpa only [F,A,sum_const,nsmul_eq_mul] using sum_fiberwise' V.attach c g
  refine ⟨T,F,fun i _ => ⟨norm_nonneg _,largest i⟩,fun _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · have size : ∑ j, F j = (V.card:ℝ) := by simpa using grouped (fun _ => 1)
    rw [size]
    exact (Nat.cast_le.mpr count).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (le_add_of_nonneg_left (sq_nonneg _)))
  · intro j
    have size : (A j).card ≤ (roots hm B k (p j)).card := by
      refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro i hi
      refine mem_image.mpr ⟨b i.val,mb i.val,?_⟩
      rw [← (mem_filter.mp hi).2,hc,Equiv.symm_apply_apply]
    exact (Nat.cast_le.mpr (size.trans card_image_le)).trans (list_count (zero_le_one.trans hb) k)
  · rw [← sum_attach V,grouped (fun j => (u j)^2),mul_sum]
    exact sum_le_sum fun i _ => hu i

end Orient.Vib.Mod
