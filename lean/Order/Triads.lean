import Order.Coordinates
import Order.Multiplicity

/-! Ordered triangles in a physical period. The two auxiliary vertices
range over the entire periodic lift, including copies across the cut. -/
open MeasureTheory LJ LJ.Local Set
open scoped Classical
noncomputable section
namespace Orient
namespace Faces

abbrev Triple := (Plane × Bits) × Plane × Plane

def valid (ℓ q : ℝ) (S : Config) (x y z : Plane) :=
  Good ℓ q S.val x ∧ Good ℓ q S.val y ∧ Good ℓ q S.val z ∧
  near ℓ x y ∧ near ℓ x z ∧ near ℓ y z

def weight (a : Triple) := |Local.cross (a.2.1-a.1.1) (a.2.2-a.1.1)|/2

def list (ℓ q : ℝ) (S : Config) (Y : Cloud) (R : ℝ) : Finset Triple :=
  (Y ×ˢ (S.trace R ×ˢ S.trace R)).filter fun a => valid ℓ q S a.1.1 a.2.1 a.2.2

variable {ℓ q R : ℝ} {S : Config} {Y : Cloud}

lemma triple_mem (h : ∀ i ∈ Y, ‖i.1‖ + 13/10*ℓ ≤ R) (a : Triple) :
    a ∈ list ℓ q S Y R ↔ a.1 ∈ Y ∧ valid ℓ q S a.1.1 a.2.1 a.2.2 := by
  simp only [list,Finset.mem_filter,Finset.mem_product,S.mem_trace]
  refine ⟨fun ⟨⟨ha,_⟩,hv⟩ => ⟨ha,hv⟩,?_⟩
  rintro ⟨ha,hv⟩
  refine ⟨?_,hv⟩
  obtain ⟨_,hy,hz,ny,nz,_⟩ := hv
  exact ⟨ha,⟨hy.1,by linarith [ny.2,h _ ha,norm_le_norm_sub_add a.2.1 a.1.1]⟩,
    hz.1,by linarith [nz.2,h _ ha,norm_le_norm_sub_add a.2.2 a.1.1]⟩

private lemma reduce_sum {f : Plane → ℝ} (h : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (S : Config) :
    (∑' x : S.val, f x.val) = ∑ x ∈ S.trace R, f x := by
  rw [tsum_subtype S.val f,tsum_eq_sum (s := S.trace R) (by
    intro x hx
    by_cases a : x ∈ S.val
    · rw [indicator_of_mem a]
      exact by_contra fun e => hx (S.mem_trace.mpr ⟨a,h x e⟩)
    · exact indicator_of_notMem a _)]
  exact Finset.sum_congr rfl fun _ hx => indicator_of_mem (S.mem_trace.mp hx).1 _

lemma covered_sum {p : Period} (h : ∀ i ∈ Y, ‖i.1‖ + 13/10*ℓ ≤ R) :
    covered p ℓ q Y ∅ =
      (∑ a ∈ list ℓ q (p.lift (points Y)) Y R, weight a) / (6*(Real.sqrt 3/2)*ℓ^2) := by
  let S := p.lift (points Y)
  dsimp only [covered,list]
  rw [Finset.sum_filter,Finset.sum_product]
  apply congrArg (fun a : ℝ => a / (6*(Real.sqrt 3/2)*ℓ^2))
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_product]
  let f (y z : Plane) := if valid ℓ q S i.1 y z then weight (i,y,z) else 0
  have h₁ : ∀ y, (∑' z : S.val, f y z.val) ≠ 0 → ‖y‖ ≤ R := by
    intro y he
    by_contra hh
    have no : ¬ near ℓ i.1 y := fun a => hh (by linarith [h i hi,a.2,norm_le_norm_sub_add y i.1])
    exact he (by simp [f,valid,no])
  have h₂ (y : Plane) : ∀ z, f y z ≠ 0 → ‖z‖ ≤ R := by
    intro z he
    have hv := of_not_not fun a : ¬ valid ℓ q S i.1 y z => he (ite_eq_right a)
    linarith [h i hi,hv.2.2.2.2.1.2,norm_le_norm_sub_add z i.1]
  simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have eq : (∑' y : S.val, ∑' z : S.val, f y.val z.val) =
      ∑ y ∈ S.trace R, ∑ z ∈ S.trace R, f y z := by
    rw [reduce_sum (f := fun y => ∑' z : S.val, f y z.val) h₁]
    exact Finset.sum_congr rfl fun y _ => reduce_sum (h₂ y) S
  refine Eq.trans ?_ eq
  refine tsum_congr fun y => tsum_congr fun z => ?_
  dsimp only [f,weight,valid,S]
  split <;> simp_all only [true_and,ite_true,ite_false]

lemma six {α : Type} (a b c d e f : α)
    (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    {ι : Type} {key : α → ι} (u : key a = key b) (v : key c = key d) (w : key e = key f)
    (ac : key a ≠ key c) (ae : key a ≠ key e) (ce : key c ≠ key e) :
    ({a,b,c,d,e,f} : Finset α).card = 6 := by
  have dis : a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f := by
    repeat' first | constructor | solve | grind
  rcases dis with ⟨a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,d₁,d₂⟩
  simp [hab,hcd,hef,a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,d₁,d₂]

end Faces
end Orient
