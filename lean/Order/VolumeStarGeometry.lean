import Order.VolumeStarDefs
import LJLocal.Defects
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! Reflecting the six spokes reverses each oriented edge. The radial
and cyclic factors therefore use different permutations of the indices. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.StarTransport
open Concrete

lemma linear_part (e : Plane ≃ᵢ Plane) (x y : Plane) :
    e.toRealLinearIsometryEquiv (y-x) = e y-e x := by
  rw [map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_sub_sub_cancel_right]

lemma spoke_inv (b : Bool) (i : Fin 6) : spoke b (spoke b i) = i := by
  cases b <;> simp [spoke]

def spokes (b : Bool) : Equiv.Perm (Fin 6) :=
  ⟨spoke b,spoke b,spoke_inv b,spoke_inv b⟩

private def side (b : Bool) : Equiv.Perm (Fin 6) :=
  if b then Equiv.neg _ else Equiv.refl _

private lemma reversed (i : Fin 6) :
    spoke true (i+1) = side true i ∧ spoke true i = side true i + 1 := by
  change (1-(i+1) : Fin 6) = -i ∧ (1-i : Fin 6) = -i+1
  constructor <;> abel

variable {e : Plane ≃ᵢ Plane} {b : Bool}

private lemma err_image (e : Plane ≃ᵢ Plane) (l : ℝ) (x y : Plane) :
    err l (e x-e y) = err l (x-y) := by
  rw [err,← dist_eq_norm,e.dist_eq,dist_eq_norm]; rfl

private lemma edge_image (h : handed e b) (x : Plane) (y : Fin 6 → Plane) (l : ℝ)
    (i : Fin 6) :
    err l (e (y (spoke b (i+1)))-e (y (spoke b i))) =
      err l (y (side b i+1)-y (side b i)) ∧
    Local.cross (e (y (spoke b i))-e x) (e (y (spoke b (i+1)))-e x) =
      Local.cross (y (side b i)-x) (y (side b i+1)-x) := by
  rw [err_image,h]
  cases b with
  | false => exact ⟨rfl,rfl⟩
  | true =>
    rw [(reversed i).1,(reversed i).2]
    constructor
    · rw [err,norm_sub_rev]; rfl
    simp only [↓reduceIte,Local.cross]
    ring

lemma fan (h : handed e b) (l lo hi : ℝ) (x : Plane) (y : Fin 6 → Plane) :
    let f := fun i => e (y (spoke b i))
    (∏ i, fall lo hi (err l (f i-e x)) * fall lo hi (err l (f (i+1)-f i)) *
      rise (1/2) (3/4) (Local.cross (f i-e x) (f (i+1)-e x) / l^2)) =
    ∏ i, fall lo hi (err l (y i-x)) * fall lo hi (err l (y (i+1)-y i)) *
      rise (1/2) (3/4) (Local.cross (y i-x) (y (i+1)-x) / l^2) := by
  dsimp only
  have d := edge_image h x y l
  simp only [fun i => (d i).1,fun i => (d i).2,Finset.prod_mul_distrib]
  have radial (i) : err l (e (y (spoke b i))-e x) = err l (y (spoke b i)-x) :=
    err_image e l _ _
  simp only [radial]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (Equiv.prod_comp (spokes b) (fun i => fall lo hi (err l (y i-x))))
      (Equiv.prod_comp (side b) (fun i => fall lo hi (err l (y (i+1)-y i)))))
    (Equiv.prod_comp (side b) (fun i =>
      rise (1/2) (3/4) (Local.cross (y i-x) (y (i+1)-x) / l^2)))

lemma others (e : Plane ≃ᵢ Plane) (b : Bool) (S : Set Plane) (l gap : ℝ)
    (x : Plane) (y : Fin 6 → Plane) :
    (∏' z : e '' S, if z.val = e x ∨ z.val ∈ range (fun i => e (y (spoke b i))) then 1
      else rise gap 1.34 (‖z.val-e x‖/l)) =
    ∏' z : S, if z.val = x ∨ z.val ∈ range y then 1 else rise gap 1.34 (‖z.val-x‖/l) := by
  let E := Equiv.Set.image e S e.injective
  rw [← E.tprod_eq]
  refine tprod_congr fun z => ?_
  have m : e z.val ∈ range (fun i => e (y (spoke b i))) ↔ z.val ∈ range y := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨spoke b i,e.injective hi⟩
    rintro ⟨i,hi⟩
    exact ⟨spoke b i,by simp only [spoke_inv,hi]⟩
  simp only [show (E z).val = e z.val from rfl,m,e.injective.eq_iff,← dist_eq_norm,e.dist_eq]

abbrev Fans (S : Set Plane) (x : Plane) :=
  {y : Fin 6 → Plane // Function.Injective y ∧ ∀ i, y i ∈ S ∧ y i ≠ x}

def fans (e : Plane ≃ᵢ Plane) (b : Bool) (S : Set Plane) (x : Plane) :
    Fans S x ≃ Fans (e '' S) (e x) where
  toFun y := ⟨fun i => e (y.val (spoke b i)),
    e.injective.comp (y.property.1.comp (spokes b).injective),fun i =>
      ⟨mem_image_of_mem e (y.property.2 _).1,e.injective.ne (y.property.2 _).2⟩⟩
  invFun y := ⟨fun i => e.symm (y.val (spoke b i)),
    e.symm.injective.comp (y.property.1.comp (spokes b).injective),fun i => by
      obtain ⟨z,hz,eq⟩ := (y.property.2 (spoke b i)).1
      simp only [← eq,e.symm_apply_apply]
      exact ⟨hz,fun he => (y.property.2 _).2 (eq.symm.trans (congrArg e he))⟩⟩
  left_inv y := Subtype.ext (funext fun i => by simp only [spoke_inv,e.symm_apply_apply])
  right_inv y := Subtype.ext (funext fun i => by simp only [spoke_inv,e.apply_symm_apply])

end Orient.Evo.Volume.StarTransport
