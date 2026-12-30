import Order.GuardRead

noncomputable section
open LJ hiding phi
open Real Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

variable {z q : Patch} {V : Finset Lattice} {l L η : ℝ} {a : Params} {U : Correction}

lemma phi_rotate (reg : Regular η L U) (sep : Apart η z (insert 0 V))
    (hz : z 0 = 0) (A : Plane ≃ₗᵢ[ℝ] Plane) (k : ℕ) :
    phi U V k (A ∘ z) = phi U V k z := by
  have same (S : Finset Lattice) (sub : S ⊆ insert 0 V) :
      listed U (A ∘ z) S = listed U z S := by
    have apart : separated none η (S.image fun i => (z i, (∅ : Bits))) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact sep i (sub hi) j (sub hj) (by rintro rfl; contradiction)
    have eq := reg.2.1 _ apart A.toIsometryEquiv
    rw [image_image] at eq
    exact eq
  have root : (A ∘ z) 0 = 0 := by simp [hz]
  have ins (t : ℝ) : insertion U V t (A ∘ z) = insertion U V t z := by
    rw [insertion_eq, insertion_eq]
    congr 1
    funext p
    unfold integrand average
    refine sum_congr rfl fun S hS => ?_
    have sub := mem_powerset.mp hS
    rw [rootDiff_eq root, rootDiff_eq hz, same _ (insert_subset_insert 0 sub),
      same S (sub.trans (subset_insert _ _))]
    simp only [Function.comp_apply, A.norm_map]
  simp only [Concrete.phi, ins]

lemma difference_rotate (m : Margin a l) (reg : Regular a.η L U) (sep : Apart l z (insert 0 V))
    (hz : z 0 = 0) (hq : q 0 = 0) (A : Plane ≃ₗᵢ[ℝ] Plane) (k : ℕ) :
    listDifference a U V k (A ∘ z) (A ∘ q) = listDifference a U V k z q := by
  have gap : a.η < l := by linarith only [m.eta, m.gap]
  have apart : Apart a.η z (insert 0 V) := fun i hi j hj ne => gap.trans (sep i hi j hj ne)
  have guard : shield a V (A ∘ z) (A ∘ q) = shield a V z q := by
    simp only [shield, Function.comp_apply, ← map_sub, A.norm_map]
  rw [listDifference, listDifference, phi_rotate reg apart hz A k, guarded, guarded, guard]
  by_cases live : Apart a.η (z+(√a.β)⁻¹ • q) (insert 0 V)
  · have root : (z+(√a.β)⁻¹ • q) 0 = 0 := by simp [hz, hq]
    have move : A ∘ z + (√a.β)⁻¹ • (A ∘ q) = A ∘ (z+(√a.β)⁻¹ • q) := by
      funext i
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rw [move, phi_rotate reg live root A k]
  have off : shield a V z q = 0 :=
    (shield_off_at m sep (x := (0:ℝ)) (q := fun _ : ℝ => q)
      (fun _ => continuousAt_const) live).self_of_nhds
  rw [off, zero_mul, zero_mul]

end Orient.Vib.Mod
