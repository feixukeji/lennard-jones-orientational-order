import SunHu.FlatGrid

/-! Signed area of the two oriented triangles in each fundamental
parallelogram. The area of periodic differences sums to zero exactly. -/
open LJ LJ.Local Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Rigid

theorem two_faces (a b c d : Plane) :
    cross (b-a) (c-a) + cross (d-c) (d-b) =
      (cross a b - cross c d) + (cross b d - cross a c) := by
  simp only [cross,PiLp.sub_apply]
  ring

theorem rotate_coercive (x y : Plane) :
    ‖x‖^2 ≤ 2*‖y-rot6 x‖^2 + 2*√3*cross x y := by
  rw [norm_sub_sq_real,inner_rot6,LinearIsometryEquiv.norm_map]
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  linarith [sq_nonneg ‖y‖]

namespace Net
variable {ι : Type*} [Fintype ι] (g : Net ι)

theorem null_area (u : ι → Plane) :
    (∑ i, cross (u (g.A i)-u i) (u (g.B i)-u i)) +
    (∑ i, cross (u (g.A (g.B i))-u (g.B i)) (u (g.B (g.A i))-u (g.A i))) = 0 := by
  have t (i : ι) := two_faces (u i) (u (g.A i)) (u (g.B i)) (u (g.B (g.A i)))
  have f := Equiv.sum_comp g.B (fun i => cross (u i) (u (g.A i)))
  have e := Equiv.sum_comp g.A (fun i => cross (u i) (u (g.B i)))
  simp only [g.commute] at f
  rw [←sum_add_distrib]
  simp only [g.commute,t,sum_add_distrib,sum_sub_distrib,f,e,sub_self,add_zero]

def err (x y : ι → Plane) :=
  (∑ i, ‖y i - rot6 (x i)‖^2) + ∑ i, ‖y (g.A i)-rot6 (x (g.B i))‖^2

theorem estimate (u : ι → Plane) :
    let x := fun i => u (g.A i)-u i
    let y := fun i => u (g.B i)-u i
    (∑ i, ‖x i‖^2) ≤ g.err x y := by
  intro x y
  have a := sum_le_sum (s:=univ) (fun i _ => rotate_coercive (x i) (y i))
  have b := sum_le_sum (s:=univ) (fun i _ => rotate_coercive (x (g.B i)) (y (g.A i)))
  have t : (∑ i, cross (x i) (y i)) +
      (∑ i, cross (x (g.B i)) (y (g.A i))) = 0 := g.null_area u
  have c := Equiv.sum_comp g.B (fun i => ‖x i‖^2)
  simp only [sum_add_distrib,←mul_sum] at a b
  unfold err
  linarith [congrArg (fun d => √3*d) t]

theorem decrease {v : ι → Plane} (h : ∑ i, v i = 0) (a : Plane) :
    (∑ i, ‖v i‖^2) ≤ ∑ i, ‖v i + a‖^2 := by
  simp only [norm_add_sq_real,sum_add_distrib,←mul_sum,←sum_inner,h,inner_zero_left,
    mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem variance [Nonempty ι] : ∃ a : Plane, (∑ i, ‖g.x i-a‖^2) ≤ g.err g.x g.y := by
  obtain ⟨a,b,u,x,y⟩ := g.decompose
  let h := fun i => g.x i-a
  let k := fun i => g.y i-b
  have t : (∑ i, ‖h i‖^2) ≤ g.err h k := by
    unfold h k
    simp_rw [x,y]
    exact g.estimate u
  have x₀ : ∑ i, h i = 0 := by unfold h; simp_rw [x]; rw [sum_sub_distrib,Equiv.sum_comp g.A,sub_self]
  have y₀ : ∑ i, k i = 0 := by unfold k; simp_rw [y]; rw [sum_sub_distrib,Equiv.sum_comp g.B,sub_self]
  have le (s t : Equiv.Perm ι) :
      (∑ i, ‖k (s i)-rot6 (h (t i))‖^2) ≤ ∑ i, ‖g.y (s i)-rot6 (g.x (t i))‖^2 := by
    have z : ∑ i, (k (s i)-rot6 (h (t i))) = 0 := by
      rw [sum_sub_distrib,←map_sum,Equiv.sum_comp s,Equiv.sum_comp t,x₀,y₀,map_zero,sub_self]
    apply (decrease z (b-rot6 a)).trans
    exact le_of_eq (sum_congr rfl fun i _ => by unfold h k;rw [map_sub];congr 2;abel)
  exact ⟨a,t.trans (add_le_add (le (Equiv.refl _) (Equiv.refl _)) (le g.A g.B))⟩

end Net
end SunHu.Rigid

