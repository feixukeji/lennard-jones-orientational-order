import Order.PatchLine

noncomputable section
open LJ Finset Filter Topology
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def patchQuadratic (U : Correction) (z v : Patch) (S : Finset Lattice) :=
  ∑ i ∈ S, ∑ d, ∑ j ∈ S, ∑ b, v i d * v j b * Vib.secondAt U z S i d j b

theorem shift_quadratic {η L : ℝ} {U : Correction} {S : Finset Lattice} {z : Patch}
    (h : Regular η L U) (sep : Vib.Apart η z S) (v : Patch) (w : Plane) :
    patchQuadratic U z v S = patchQuadratic U z (fun i => v i - w) S := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, Vib.Apart η (z+t • v) S := by
    unfold Vib.Apart
    refine (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j hj => ?_
    by_cases ne : i = j
    · exact .of_forall fun _ hne => (hne ne).elim
    have cont : Continuous (fun t : ℝ => ‖(z+t • v) i-(z+t • v) j‖) := by
      simp only [Pi.add_apply,Pi.smul_apply]
      fun_prop
    have gap : η < ‖(z+(0:ℝ) • v) i-(z+(0:ℝ) • v) j‖ := by
      simpa using sep i hi j hj ne
    exact (cont.continuousAt.eventually (lt_mem_nhds gap)).mono fun _ ht _ => ht
  let u : Patch := fun i => v i-w
  have same : (fun t : ℝ => Vib.listed U (z+t • u) S) =ᶠ[𝓝 0]
      fun t => Vib.listed U (z+t • v) S := by
    filter_upwards [near] with t ht
    have apart : separated none η (S.image fun i => ((z+t • v) i,(∅:Bits))) := by
      intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact ht i hi j hj (by rintro rfl; contradiction)
    have eq := h.2.1 _ apart (IsometryEquiv.addRight (-(t • w)))
    rw [image_image] at eq
    have shift : z+t • u = fun i => (z+t • v) i + -(t • w) := by
      funext i
      simp only [u,Pi.add_apply,Pi.smul_apply,sub_eq_add_neg,smul_add,smul_neg,add_assoc]
    rw [shift]
    exact eq
  exact ((Vib.listed_line h sep v).congr same).second.unique (Vib.listed_line h sep u).second

lemma insertion_quadratic (U : Correction) (z v : Patch) {S : Finset Lattice} {r : Lattice}
    (hr : r ∉ S) (vr : v r = 0) :
    patchQuadratic U z v (insert r S) - patchQuadratic U z v S =
      ∑ i ∈ S, ∑ d, ∑ j ∈ S, ∑ b,
        v i d * v j b * (Vib.secondAt U z (insert r S) i d j b - Vib.secondAt U z S i d j b) := by
  simp [patchQuadratic,hr,vr,mul_sub,sum_sub_distrib]

end Orient.Swap.Str
