import LJLow.CrIndex
import LJLow.CrSchur

/-! # Lemma 11.6. Displacements and crowded sites outside the good region -/

open Set Filter Topology MeasureTheory
namespace LJ.Low.Index
open LJ LowStatement SPair
variable {N R : ℕ} {m n ℓ τ : ℝ} {B S : Finset Site} {x : Mob N}

lemma energy_nonneg (P : SPair m n ℓ) (G : Ker) (Y D : Set Plane) :
    0 ≤ energy P G Y D :=
  add_nonneg (tsum_nonneg (pair_pos _ _ _)) (integral_nonneg fun _ => sq_nonneg _)

lemma pair_list_le (P : SPair m n ℓ) (hl : 0 < ℓ)
    (hi : Function.Injective (atTag (S := S) ℓ x)) {D : Set Plane} (W : Finset (Plane × Plane))
    (hw : ∀ p ∈ W, (p.1 ∈ frY ℓ S x ∧ p.2 ∈ frY ℓ S x ∧ p.1 ≠ p.2) ∧ p.1 ∈ D) :
    ∑ p ∈ W, P.w (p.1 - p.2) ≤ ∑' p, pairTerm P (frY ℓ S x) D p := by
  classical
  let f : W → Bonds (frY ℓ S x) := fun p => ⟨p.val,(hw _ p.property).1⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun p : Bonds (frY ℓ S x) => p.val) h)
  have hh := (pair_summable P hl hi D).sum_le_tsum (Finset.univ.image f) (fun _ _ => pair_pos _ _ _ _)
  rw [Finset.sum_image hf.injOn] at hh
  rw [← Finset.sum_coe_sort W (fun p => P.w (p.1 - p.2))]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) hh
  simp [f,pairTerm,(hw _ p.property).2]

lemma bonds_le (P : SPair m n ℓ) (hl : 0 < ℓ)
    (hi : Function.Injective (atTag (S := S) ℓ x)) (G : Ker) (D : Set Plane)
    (W : Finset (Plane × Plane)) (hw : ∀ p ∈ W, (p.1 ∈ frY ℓ S x ∧ p.2 ∈ frY ℓ S x ∧ p.1 ≠ p.2) ∧ p.1 ∈ D) :
    ∑ p ∈ W, P.w (p.1 - p.2) ≤ energy P G (frY ℓ S x) D := by
  exact le_add_of_le_of_nonneg (pair_list_le P hl hi W hw) (integral_nonneg fun _ => sq_nonneg _)

theorem outside_length (P : SPair m n ℓ) (hl : 0 < ℓ) (hR : 1 ≤ R) (hB : B.Nonempty)
    (hr : ∀ v ∈ B, rot60 v ∈ B) (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ d C : ℝ, 0 ≤ d ∧ 0 ≤ C ∧ ∀ τ, 0 < τ → τ ≤ 1/100 →
    ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Cψ S ψ, WallCut ℓ Cψ S ψ → ∀ N (x : Mob N),
    Function.Injective (atTag (S := S) ℓ x) → ∀ G D (T : Finset (Fin N)),
      (∀ i ∈ T, ∀ z, ‖z - x i‖ ≤ d → z ∈ D) →
      ∑ i ∈ T, ‖crField θ₀ θ₁ ψ B ℓ τ R S x i‖ ^ 2 ≤ C * energy P G (frY ℓ S x) D := by
  obtain ⟨d,C,hd,hC,h⟩ := local_field_energy P hl hR hB hr hs
  refine ⟨d,C,hd,hC,?_⟩
  intro τ ht ht' θ₀ θ₁ hθ Cψ S ψ hw N x hi G D T he
  obtain ⟨W,hW,h'⟩ := h τ ht ht' θ₀ θ₁ hθ Cψ S ψ hw N x (mobile_inj hi) T
  refine h'.trans (mul_le_mul_of_nonneg_left (bonds_le P hl hi G D W ?_) hC)
  intro p hp
  obtain ⟨h1,i,hii,h2,_⟩ := hW p hp
  have hY : frY ℓ S x = frozenConf ℓ S x := tag_range ℓ S x
  rw [hY]
  exact ⟨h1,he i hii _ h2⟩

open Classical
/-- Only particles with a close mobile neighbour need to be removed for the Schur estimate. -/
noncomputable def crowd (ℓ : ℝ) (x : Mob N) :=
  Finset.univ.filter fun i => ∃ j, i ≠ j ∧ ‖x i - x j‖ < 8/10 * ℓ

lemma crowd_sep (ℓ : ℝ) (x : Mob N) : Separated (8/10 * ℓ) x (crowd ℓ x)ᶜ := by
  intro i hi j _ hj
  exact le_of_not_gt fun h => Finset.mem_compl.mp hi
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,h⟩)

theorem crowd_bound (P : SPair m n ℓ) (hl : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S N (x : Mob N), Function.Injective (atTag (S := S) ℓ x) →
    ∀ G (D : Set Plane), (∀ i, x i ∉ D → ∀ j, i ≠ j → 8/10 * ℓ ≤ ‖x i - x j‖) →
      ((crowd ℓ x).card : ℝ) ≤ C * energy P G (frY ℓ S x) D := by
  classical
  obtain ⟨w,hw,h⟩ := P.low
  refine ⟨w⁻¹,by positivity,?_⟩
  intro S N x hi G D hD
  let A := crowd ℓ x
  have ha : ∀ i : A, ∃ j, i.val ≠ j ∧ ‖x i.val - x j‖ < 8/10 * ℓ :=
    fun i => (Finset.mem_filter.mp i.property).2
  choose j hj hj' using ha
  let f : A → Plane × Plane := fun i => (x i.val,x (j i))
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (mobile_inj hi (congrArg Prod.fst he))
  have hW : ∀ p ∈ Finset.univ.image f,
      (p.1 ∈ frY ℓ S x ∧ p.2 ∈ frY ℓ S x ∧ p.1 ≠ p.2) ∧ p.1 ∈ D := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨⟨.inl i.val,rfl⟩,⟨.inl (j i),rfl⟩,(mobile_inj hi).ne (hj i)⟩,
      by_contra fun hh => (hj' i).not_ge (hD _ hh _ (hj i))⟩
  have he := bonds_le P hl hi G D _ hW
  rw [Finset.sum_image hf.injOn] at he
  rw [le_inv_mul_iff₀ hw]
  refine le_trans (b := ∑ _i : A, w) ?_ ((Finset.sum_le_sum fun i _ => ?_).trans he)
  · simp [nsmul_eq_mul,A,mul_comm]
  · exact h _ (sub_ne_zero.mpr ((mobile_inj hi).ne (hj i))) ((hj' i).le.trans (by linarith))

end LJ.Low.Index
