import SunHu.DefSimplex

/-! A common point off the three supporting lines has a strictly
positive barycentric representation. This yields actual area
disjointness for the near-unit triangles in a separated star system. -/
open LJ Finset MeasureTheory Real
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex

def line (a b : Plane) := (fun z => z+(-a)) ⁻¹' (Submodule.span ℝ ({b-a} : Set Plane) : Set Plane)
theorem line_null (a b : Plane) : volume (line a b) = 0 := by
  rw [line,measure_preimage_add_right]
  apply Measure.addHaar_submodule
  intro e
  have t := finrank_span_le_card (R:=ℝ) ({b-a} : Set Plane)
  rw [e,finrank_top] at t
  norm_num [Plane] at t

theorem mem_line {a b z : Plane} {t : ℝ} (h : z-a = t • (b-a)) : z ∈ line a b :=
  Submodule.mem_span_singleton.mpr ⟨t,h.symm⟩

def skeleton (x y z : Plane) := (line x y ∪ line x z) ∪ line y z
theorem skeleton_null (x y z : Plane) : volume (skeleton x y z) = 0 :=
  measure_union_null (measure_union_null (line_null _ _) (line_null _ _)) (line_null _ _)

theorem strict {v w z t : Plane} (h : Triangle (w-v) (t-v) (z-v))
    (regular : z ∉ skeleton v w t) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A+B+C = 1 ∧
      A • v + B • w + C • t = z := by
  obtain ⟨B,C,b,c,k,e⟩ := h
  refine ⟨1-B-C,B,C,?_,?_,?_,by ring,?_⟩
  · by_contra! u
    have l : B = 1-C := by linarith
    have g : z-w = C • (t-w) := by
      rw [show z = B • (w-v)+C • (t-v)+v from sub_eq_iff_eq_add.mp e,l]
      module
    exact regular (Or.inr (mem_line g))
  · by_contra! u
    rw [show B = 0 by linarith,zero_smul,zero_add] at e
    exact regular (Or.inl (Or.inr (mem_line e)))
  · by_contra! u
    rw [show C = 0 by linarith,zero_smul,add_zero] at e
    exact regular (Or.inl (Or.inl (mem_line e)))
  · rw [sub_eq_iff_eq_add.mp e]
    module

variable {κ : Type} {x : κ → Plane} {T S : Finset κ} {z : Plane}

def Bary (T S : Finset κ) (x : κ → Plane) (z : Plane) :=
  ∃ f : κ → ℝ, (∀ i, 0 ≤ f i) ∧ (∀ i, 0 < f i ↔ i ∈ T) ∧
    (∑ i ∈ S, f i) = 1 ∧ ∑ i ∈ S, f i • x i = z

theorem bary [DecidableEq κ] {i j k : κ} (hs : ({i,j,k}:Finset κ) ⊆ S)
    (h : Triangle (x j-x i) (x k-x i) (z-x i)) (r : z ∉ skeleton (x i) (x j) (x k)) :
    Bary {i,j,k} S x z := by
  obtain ⟨A,B,C,a,b,c,m,y⟩ := strict h r
  let f (u : κ) (w : ℝ) (v : κ) := if u = v then w else 0
  refine ⟨fun v => f i A v + f j B v + f k C v,?_,?_,?_,?_⟩
  · intro v
    simp only [f]
    split_ifs <;> linarith
  · intro v
    simp only [f,mem_insert,mem_singleton,eq_comm (a:=v)]
    split_ifs <;> grind
  · simp only [f,sum_add_distrib,sum_ite_eq,ite_eq_left (hs (by simp : i ∈ ({i,j,k}:Finset κ))),
      ite_eq_left (hs (by simp : j ∈ ({i,j,k}:Finset κ))),
      ite_eq_left (hs (by simp : k ∈ ({i,j,k}:Finset κ)))]
    exact m
  · have u (i : κ) (w : ℝ) (e : i ∈ S) : ∑ v ∈ S, f i w v • x v = w • x i := by
      rw [sum_eq_single_of_mem i e]
      · simp [f]
      · intro v _ ne
        simp [f,Ne.symm ne]
    simp only [add_smul,sum_add_distrib]
    rw [u _ _ (hs (by simp)),u _ _ (hs (by simp)),u _ _ (hs (by simp))]
    exact y


variable {U : Finset κ}

theorem Bary.subset (a : Bary T S x z) (b : Bary U S x z)
    (card : S.card ≤ 6) (inc : T ⊆ S)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 49/50 ≤ ‖x i-x j‖^2)
    (up₁ : ∀ i ∈ T, ∀ j ∈ T, ‖x i-x j‖^2 ≤ 51/50)
    (up₂ : ∀ i ∈ U, ∀ j ∈ U, ‖x i-x j‖^2 ≤ 51/50) : T ⊆ U := by
  obtain ⟨f,fp,fs,fm,fy⟩ := a
  obtain ⟨g,gp,gs,gm,gy⟩ := b
  let w (i) := f i-g i
  have s : ∑ i ∈ S,w i = 0 := by simp [w,sum_sub_distrib,fm,gm]
  have t : ∑ i ∈ S,w i • x i = 0 := by simp [w,sub_smul,sum_sub_distrib,fy,gy]
  have p₁ (i) (h : 0 < w i) : i ∈ T :=
    (fs i).mp ((gp i).trans_lt (sub_pos.mp h))
  have p₂ (i) (h : w i < 0) : i ∈ U :=
    (gs i).mp ((fp i).trans_lt (sub_neg.mp h))
  intro i hi
  have v := determinate s t card sep
    (fun _ _ _ _ a b => up₁ _ (p₁ _ a) _ (p₁ _ b))
    (fun _ _ _ _ a b => up₂ _ (p₂ _ a) _ (p₂ _ b)) _ (inc hi)
  exact (gs i).mp (((fs i).mpr hi).trans_le (sub_nonpos.mp v))

end SunHu.Defect.Hex
