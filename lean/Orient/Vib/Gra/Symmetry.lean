import Orient.Vib.Gra.Average
import Orient.Vib.Smooth

/-! Covariance of the actual static list derivatives. The lattice action
includes reflections; no symmetry of the finite periodic correction is
required. -/
noncomputable section
open LJ hiding phi
open LJ.Local Orient.Concrete Finset Filter Topology
open MeasureTheory hiding average
open scoped Classical
namespace Orient.Vib

structure LatticeSymmetry where
  σ : Equiv.Perm Lattice
  Q : Plane ≃ₗᵢ[ℝ] Plane
  zero : σ 0 = 0
  comm : ∀ v, pt (σ v) = Q (pt v)

namespace LatticeSymmetry
def rotation : LatticeSymmetry where
  σ := ⟨R,fun v => -R (R v),fun v => by simp only [R_three,neg_neg],
    fun v => by simp only [R_neg,R_three,neg_neg]⟩
  Q := rot6
  zero := by decide
  comm := pt_R

def reflectIndex (v : Lattice) : Lattice := (v.1+v.2,-v.2)

lemma reflect_twice (v : Lattice) : reflectIndex (reflectIndex v) = v := by
  ext <;> simp [reflectIndex]

def reflection : LatticeSymmetry where
  σ := ⟨reflectIndex,reflectIndex,reflect_twice,reflect_twice⟩
  Q := Rigid.W.trans Rigid.Z.symm
  zero := by decide
  comm v := by
    change pt (reflectIndex v) = Rigid.Z.symm (Rigid.W (pt v))
    apply Rigid.Z.injective
    rw [LinearIsometryEquiv.apply_symm_apply,Rigid.Z_apply,Rigid.W_apply]
    apply Complex.ext <;> simp [pt,triPoint,reflectIndex]
    ring

variable (s : LatticeSymmetry)

lemma scaled (l : ℝ) (v : Lattice) : triPoint l (s.σ v) = s.Q (triPoint l v) := by
  rw [pt_scale,pt_scale,s.comm,map_smul]

lemma offsets_image (t : ℝ) : (offsets t).image s.σ = offsets t := by
  have h (v) : s.σ v ∈ offsets t ↔ v ∈ offsets t := by
    rw [offsets_iff,offsets_iff,s.comm,s.Q.norm_map,← s.zero,s.σ.injective.ne_iff]
    simp [s.zero]
  ext i
  exact ⟨fun hi => by obtain ⟨v,hv,rfl⟩ := mem_image.mp hi; exact (h _).mpr hv,
    fun hi => mem_image.mpr ⟨s.σ.symm i,(h _).mp (by simpa using hi),by simp⟩⟩

def act (z : Patch) : Patch := fun v => s.Q (z (s.σ.symm v))

variable {η L l : ℝ} {U : Correction} {z : Patch}

lemma listed_image (h : Regular η L U) {V : Finset Lattice} (sep : Apart η z V) :
    listed U (s.act z) (V.image s.σ) = listed U z V := by
  have a : separated none η (V.image fun i => (z i,(∅:Bits))) := by
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact sep i hi j hj (by rintro rfl; contradiction)
  have e := h.2.1 _ a s.Q.toIsometryEquiv
  rw [image_image] at e
  simp only [listed,image_image,act,Function.comp_def,Equiv.symm_apply_apply]
  exact e

lemma insertion_image (h : Regular η L U) (hz : z 0 = 0)
    {V : Finset Lattice} (sep : Apart η z (insert 0 V)) (t : ℝ) :
    insertion U (V.image s.σ) t (s.act z) = insertion U V t z := by
  rw [insertion_eq,insertion_eq]
  have z0 : s.act z 0 = 0 := by
    have e : s.σ.symm 0 = 0 := s.σ.symm_apply_eq.mpr s.zero.symm
    simp [act,e,hz]
  have inj : Function.Injective (fun S : Finset Lattice => S.image s.σ) := by
    intro A B he
    dsimp only at he
    ext i
    simpa only [mem_image,s.σ.injective.eq_iff,exists_eq_right] using
      (show s.σ i ∈ A.image s.σ ↔ s.σ i ∈ B.image s.σ by rw [he])
  congr 1
  funext p
  unfold integrand average
  rw [powerset_image,sum_image inj.injOn]
  apply sum_congr rfl
  intro S hS
  have sub := mem_powerset.mp hS
  have g := insert_subset_insert (0:Lattice) sub
  rw [rootDiff_eq z0,rootDiff_eq hz,← s.zero,← image_insert,s.zero,
    s.listed_image h (fun i hi j hj => sep _ (g hi) _ (g hj)),
    s.listed_image h (fun i hi j hj => sep _ (g (mem_insert_of_mem hi))
      _ (g (mem_insert_of_mem hj)))]
  rw [prod_image s.σ.injective.injOn]
  congr 1
  apply prod_congr rfl
  intro i _
  have a : s.σ i ∈ S.image s.σ ↔ i ∈ S := by
    simp only [mem_image,s.σ.injective.eq_iff,exists_eq_right]
  simp only [act,s.Q.norm_map,Equiv.symm_apply_apply,a]

theorem phi_image (h : Regular η L U) (hz : z 0 = 0) {r : ℝ}
    (sep : Apart η z (insert 0 (offsets r))) (k : ℕ) :
    phi U (offsets r) k (s.act z) = phi U (offsets r) k z := by
  have a (t) := s.insertion_image h hz sep t
  simp only [s.offsets_image] at a
  simp only [Concrete.phi,a]

lemma perturb (z : Patch) (l t : ℝ) :
    s.act (triPoint l + t • z) = triPoint l + t • s.act z := by
  funext v
  simp only [act,Pi.add_apply,Pi.smul_apply,map_add,map_smul,← s.scaled,
    Equiv.apply_symm_apply]

theorem static_covariant (h : Regular η L U) (hz : z 0 = 0) (hl : η < l) (r : ℝ) (k : ℕ) :
    deriv (fun t : ℝ => phi U (offsets r) k (triPoint l+t • s.act z)) 0 =
      deriv (fun t : ℝ => phi U (offsets r) k (triPoint l+t • z)) 0 := by
  let V := insert 0 (offsets r)
  have a : ∀ᶠ t : ℝ in 𝓝 0, Apart η (triPoint l+t • z) V := by
    unfold Apart
    refine (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j hj => ?_
    by_cases ne : i = j
    · exact .of_forall fun _ ne' => (ne' ne).elim
    have c : Continuous (fun t : ℝ => ‖(triPoint l+t • z) i-(triPoint l+t • z) j‖) := by
      simp only [Pi.add_apply,Pi.smul_apply]; fun_prop
    have q : η < ‖(triPoint l+(0:ℝ) • z) i-(triPoint l+(0:ℝ) • z) j‖ := by
      simpa using tri_apart hl V i hi j hj ne
    exact (c.continuousAt.eventually (lt_mem_nhds q)).mono fun _ e _ => e
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [a] with t ht
  rw [← s.perturb]
  exact s.phi_image h (by simp [hz,triPoint_zero]) ht k

end LatticeSymmetry
end Orient.Vib
