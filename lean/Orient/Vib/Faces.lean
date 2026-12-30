import Orient.Vib.Orbit
import LJLow.Taylor

/-! Sharp discrete Korn inequalities. The area term cancels by adding
the inequalities for the two opposite orientations. All sums are over
the sites of an arbitrary period, or over the plane for a finite support. -/
noncomputable section
open LJ LJ.Local Real
namespace Orient.Vib

private lemma coordinates (x y u v : ℝ) :
    let g := x^2+y^2+(u^2+v^2)+((u-x)^2+(v-y)^2)
    let l := x^2+(u/2+√3/2*v)^2+((x-u)/2+√3/2*(v-y))^2
    let c := 2*√3*(x*v-y*u)
    g ≤ 4*l+c ∧ 4*l ≤ 3*g+c := by
  intro g l c
  have h : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have e : 4*l+c-g = (√3*x+2*v-y)^2 := by
    unfold g l c
    linear_combination (v^2+(v-y)^2-x^2)*h
  have f : 3*g+c-4*l = (√3*y-2*u+x)^2 := by
    unfold g l c
    linear_combination (-v^2-(v-y)^2-y^2)*h
  exact ⟨sub_nonneg.mp (e.symm ▸ sq_nonneg _),sub_nonneg.mp (f.symm ▸ sq_nonneg _)⟩

def proj (v : Lattice) (a : Plane) := (inner ℝ (pt v) a)^2 / ‖pt v‖^2

lemma face (v : Lattice) (hr : 0 < ‖pt v‖) (a b : Plane) :
    let g := ‖a‖^2 + ‖b‖^2 + ‖b-a‖^2
    let l := proj v a + proj (R v) b + proj (R (R v)) (b-a)
    let c := 2*√3*Local.cross a b
    g ≤ 4*l+c ∧ 4*l ≤ 3*g+c := by
  let d := pt v
  let X := inner ℝ d
  let Y := Local.cross d
  have n (p : Plane) : (X p)^2 + (Y p)^2 = ‖d‖^2 * ‖p‖^2 := by
    unfold X Y; rw [cross_sq]; ring
  have m : (X b-X a)^2 + (Y b-Y a)^2 = ‖d‖^2 * ‖b-a‖^2 := by
    rw [← n]
    simp only [X,Y,inner_sub_right,Local.cross,PiLp.sub_apply]; ring
  have c : X a*Y b-Y a*X b = ‖d‖^2 * Local.cross a b := by
    simp only [X,Y,Local.cross,inner_coord,norm_sq_coord]; ring
  have j (p : Plane) : inner ℝ (rot6 d) p = X p/2 + √3/2*Y p := by
    rw [real_inner_comm,inner_rot6]
  have k : inner ℝ (rot6 (rot6 d)) (b-a) = (X a-X b)/2 + √3/2*(Y b-Y a) := by
    rw [rot6_rot6,inner_sub_left,inner_sub_right,j,j,inner_sub_right]
    unfold X; ring
  have p := coordinates (X a) (Y a) (X b) (Y b)
  dsimp only at p ⊢
  rw [n,n,m,c] at p
  have hd : 0 < ‖d‖ := hr
  simp only [proj,pt_R,LinearIsometryEquiv.norm_map]
  simp only [← show d = pt v from rfl,j,k]
  constructor <;> field_simp <;> unfold X Y at * <;> linarith only [p.1,p.2]

structure Crystal (ι : Type) where
  tr : Lattice → ι ≃ ι
  shift : ∀ v w i, tr (v+w) i = tr w (tr v i)
  zero : ∀ i, tr 0 i = i
  u : ι → Plane
  finite : Function.HasFiniteSupport u

namespace Crystal
variable {ι : Type} (A : Crystal ι)

def diff (v : Lattice) (i : ι) := A.u (A.tr v i) - A.u i
def grad (v : Lattice) := ∑' i, ‖A.diff v i‖^2
def long (v : Lattice) := ∑' i, proj v (A.diff v i)
def area (v : Lattice) := ∑' i, Local.cross (A.u i) (A.u (A.tr v i))

lemma summable (v : Lattice) {f : Plane → Plane → ℝ} (hf : f 0 0 = 0) :
    Summable (fun i => f (A.u i) (A.u (A.tr v i))) := by
  apply summable_of_hasFiniteSupport
  have a : (Function.support A.u).Finite := A.finite
  apply (a.union (a.preimage (A.tr v).injective.injOn)).subset
  intro i hi
  by_contra hn
  simp only [Set.mem_union,Set.mem_preimage,Function.mem_support,not_or,not_not] at hn
  exact hi (by simp [hn.1,hn.2,hf])

lemma grad_sum (v : Lattice) : HasSum (fun i => ‖A.diff v i‖^2) (A.grad v) :=
  (A.summable v (f := fun a b => ‖b-a‖^2) (by simp)).hasSum
lemma long_sum (v : Lattice) : HasSum (fun i => proj v (A.diff v i)) (A.long v) :=
  (A.summable v (f := fun a b => proj v (b-a)) (by simp [proj])).hasSum
lemma area_sum (v : Lattice) : HasSum (fun i => Local.cross (A.u i) (A.u (A.tr v i))) (A.area v) :=
  (A.summable v (f := Local.cross) (by simp [Local.cross])).hasSum

lemma diff_neg (v : Lattice) (i : ι) : A.diff (-v) (A.tr v i) = -A.diff v i := by
  rw [diff,diff,← A.shift,add_neg_cancel,A.zero,neg_sub]
lemma grad_neg (v : Lattice) : A.grad (-v) = A.grad v := by
  unfold grad
  rw [← (A.tr v).tsum_eq]
  simp only [diff_neg,norm_neg]
lemma long_neg (v : Lattice) : A.long (-v) = A.long v := by
  unfold long
  rw [← (A.tr v).tsum_eq]
  simp [diff_neg,proj,pt_neg]
lemma area_neg (v : Lattice) : A.area (-v) = -A.area v := by
  unfold area
  rw [← (A.tr v).tsum_eq,← tsum_neg]
  refine tsum_congr fun i => ?_
  rw [← A.shift,add_neg_cancel,A.zero]
  unfold Local.cross; ring

lemma diff_sub (v w : Lattice) (i : ι) :
    A.diff (w-v) (A.tr v i) = A.diff w i - A.diff v i := by
  simp only [diff,← A.shift,add_sub_cancel,sub_sub_sub_cancel_right]

lemma area_face (v w : Lattice) : HasSum
    (fun i => Local.cross (A.diff v i) (A.diff w i))
    (A.area v + A.area (w-v) - A.area w) := by
  refine HasSum.congr_fun (((A.area_sum v).add ((A.tr v).hasSum_iff.mpr
    (A.area_sum (w-v)))).sub (A.area_sum w)) ?_
  intro i
  simp only [diff,Function.comp_apply,← A.shift,add_sub_cancel,Local.cross,PiLp.sub_apply]
  ring

lemma one_face (v : Lattice) (hr : 0 < ‖pt v‖) :
    let g := orbit A.grad v
    let l := orbit A.long v
    let c := 2*√3*(A.area v+A.area (R (R v))-A.area (R v))
    g ≤ 4*l+c ∧ 4*l ≤ 3*g+c := by
  have g := ((A.grad_sum v).add (A.grad_sum (R v))).add
    ((A.tr v).hasSum_iff.mpr (A.grad_sum (R (R v))))
  have l := (((A.long_sum v).add (A.long_sum (R v))).add
    ((A.tr v).hasSum_iff.mpr (A.long_sum (R (R v))))).mul_left 4
  have c := (A.area_face v (R v)).mul_left (2*√3)
  rw [← R_two] at c
  have d (i) : A.diff (R (R v)) (A.tr v i) = A.diff (R v) i - A.diff v i := by
    rw [R_two,diff_sub]
  exact ⟨hasSum_le (fun i => by simpa only [Function.comp_apply,d] using
      (face v hr (A.diff v i) (A.diff (R v) i)).1) g (l.add c),
    hasSum_le (fun i => by simpa only [Function.comp_apply,d] using
      (face v hr (A.diff v i) (A.diff (R v) i)).2) l ((g.mul_left 3).add c)⟩

theorem longitudinal (v : Lattice) (hr : 0 < ‖pt v‖) :
    orbit A.grad v ≤ 4*orbit A.long v ∧ 4*orbit A.long v ≤ 3*orbit A.grad v := by
  have a := A.one_face v hr
  have b := A.one_face (-v) (by simpa only [pt_neg,norm_neg] using hr)
  simp only [orbit,R_neg,grad_neg,long_neg,area_neg] at a b ⊢
  constructor <;> linarith

end Crystal
end Orient.Vib
