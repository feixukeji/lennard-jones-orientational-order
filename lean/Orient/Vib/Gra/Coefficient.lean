import Orient.Vib.Gra.Symmetry
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The static offset coefficients at an individual dyadic scale. -/
noncomputable section
open LJ hiding phi
open MeasureTheory hiding average
open Filter Topology Finset Orient.Concrete
open scoped Classical RealInnerProductSpace
namespace Orient.Vib

lemma phi_on_list {V : Finset Lattice} {X Y : Patch} (h : ∀ i ∈ V, X i = Y i)
    (U : Correction) (k : ℕ) : phi U V k X = phi U V k Y := by
  have w (t) : insertion U V t X = insertion U V t Y := by
    unfold insertion
    congr 1
    funext p
    apply sum_congr rfl
    intro S hS
    have e : S.image (fun i => (X i,(∅:Bits))) = S.image (fun i => (Y i,∅)) :=
      image_congr fun i hi => Prod.ext (h i (mem_powerset.mp hS hi)) rfl
    dsimp only
    rw [e]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [h i hi]
  simp only [phi,w]

def padList (V : Finset Lattice) (z : V → Plane) (i : Lattice) :=
  if h : i ∈ V then z ⟨i,h⟩ else 0

def listPhi (U : Correction) (l : ℝ) (k : ℕ) (V : Finset Lattice) (z : V → Plane) :=
  phi U V k (triPoint l + padList V z)

def staticDerivative (U : Correction) (l : ℝ) (k : ℕ) (V : Finset Lattice) (z : Patch) :=
  deriv (fun t : ℝ => phi U V k (triPoint l+t • z)) 0

variable {V : Finset Lattice} {U : Correction} {η L l : ℝ}

theorem derivative_on_list (h : Regular η L U) (he : 0 ≤ η) (hl : η < l) (hv : 0 ∉ V)
    (k : ℕ) (z : Patch) :
    staticDerivative U l k V z = fderiv ℝ (listPhi U l k V) 0 (fun i => z i) := by
  let y := fun (w : V → Plane) => triPoint l + padList V w
  have z0 (w) : y w 0 = 0 := by simp [y,padList,hv,triPoint_zero]
  have a : y 0 = triPoint l := by ext1 i; simp [y,padList]
  have m (i) : ContDiffAt ℝ 6 (fun w => y w i) 0 := by
    by_cases hi : i ∈ V
    · simp only [y,Pi.add_apply,padList,dite_eq_left hi]
      fun_prop
    · simp only [y,Pi.add_apply,padList,dite_eq_right hi]
      exact contDiffAt_const
  have reg : ContDiffAt ℝ 6 (listPhi U l k V) 0 := phi_smooth h he z0 hv
    (by rw [a]; exact tri_apart hl _) m k
  let u := fun i : V => z i
  have e : ∀ t : ℝ, phi U V k (triPoint l+t • z) = listPhi U l k V (t • u) :=
    fun t => phi_on_list (fun i hi => by simp [padList,hi,u]) U k
  have der := (reg.differentiableAt (by norm_num)).hasFDerivAt
  have du : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const u
  have d : HasFDerivAt (listPhi U l k V) (fderiv ℝ (listPhi U l k V) 0) ((0:ℝ) • u) := by
    rw [zero_smul]; exact der
  unfold staticDerivative
  simp_rw [e]
  exact (d.comp_hasDerivAt 0 du).deriv

def slot (V : Finset Lattice) (i : Lattice) : Plane →L[ℝ] (V → Plane) :=
  ContinuousLinearMap.pi fun j => if i = j.val then ContinuousLinearMap.id ℝ Plane else 0

lemma slot_apply (i : Lattice) (x : Plane) (j : V) :
    slot V i x j = if i = j.val then x else 0 := by
  by_cases h : i = j.val <;> simp [slot,h]

def staticCoeff (U : Correction) (l : ℝ) (k : ℕ) (V : Finset Lattice) (i : Lattice) :=
  (InnerProductSpace.toDual ℝ Plane).symm ((fderiv ℝ (listPhi U l k V) 0).comp (slot V i))

lemma static_apply (U : Correction) (l : ℝ) (k : ℕ) (V : Finset Lattice)
    (i : Lattice) (x : Plane) :
    ⟪staticCoeff U l k V i,x⟫ = fderiv ℝ (listPhi U l k V) 0 (slot V i x) := by
  rw [staticCoeff,InnerProductSpace.toDual_symm_apply]
  rfl

lemma static_total (h : Regular η L U) (he : 0 ≤ η) (hl : η < l) (hv : 0 ∉ V)
    (k : ℕ) (z : Patch) :
    ∑ i ∈ V, ⟪staticCoeff U l k V i,z i⟫ = staticDerivative U l k V z := by
  simp only [static_apply,← map_sum,derivative_on_list h he hl hv]
  congr 1
  funext j
  simp only [Finset.sum_apply,slot_apply,sum_ite_eq',j.property,ite_true]

theorem static_dilation (h : Regular η L U) (he : 0 ≤ η) (hl : η < l) (hv : 0 ∉ V)
    (k : ℕ) :
    ∑ i ∈ V, ⟪staticCoeff U l k V i,pt i⟫ =
      deriv (fun x => phi U V k (triPoint x)) l := by
  rw [static_total h he hl hv,staticDerivative]
  have e (t : ℝ) : triPoint l + t • pt = triPoint (l+t) := by
    funext i; rw [Pi.add_apply,Pi.smul_apply,pt_scale,pt_scale,add_smul]
  simp_rw [e]
  simpa only [add_zero] using deriv_comp_const_add
    (f := fun x => phi U V k (triPoint x)) (x := 0) l

private lemma single_test (h : Regular η L U) (he : 0 ≤ η) (hl : η < l) (hv : 0 ∉ V)
    (k : ℕ) (i : Lattice) (x : Plane) :
    staticDerivative U l k V (fun j => if i = j then x else 0) =
      ⟪staticCoeff U l k V i,x⟫ := by
  rw [derivative_on_list h he hl hv,static_apply]
  congr 1
  exact funext fun j => (slot_apply i x j).symm

theorem static_symmetry (h : Regular η L U) (he : 0 ≤ η) (hl : η < l)
    (k : ℕ) (r : ℝ) (s : LatticeSymmetry) (i : Lattice) (hi : i ∈ offsets r) :
    staticCoeff U l k (offsets r) (s.σ i) = s.Q (staticCoeff U l k (offsets r) i) := by
  have hv : 0 ∉ offsets r := by simp [offsets_iff]
  apply ext_inner_right ℝ
  intro z
  obtain ⟨x,rfl⟩ := s.Q.surjective z
  rw [s.Q.inner_map_map]
  let w : Patch := fun j => if i = j then x else 0
  have eq : s.act w = fun j => if s.σ i = j then s.Q x else 0 := by
    funext j
    simp only [LatticeSymmetry.act,w,s.σ.eq_symm_apply]
    split <;> simp
  have e := s.static_covariant h (z := w) (by simp [w,ne_of_mem_of_not_mem hi hv]) hl r k
  change staticDerivative U l k (offsets r) (s.act w) =
    staticDerivative U l k (offsets r) w at e
  rw [eq,single_test h he hl hv] at e
  exact e.trans (single_test h he hl hv k i x)

end Orient.Vib
