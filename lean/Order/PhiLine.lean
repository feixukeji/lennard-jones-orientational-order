import Order.ProfileIntegral
import Order.CoeffCost
import Order.RootCharges

/-! The first two directional estimates in (A.1). The bound is uniform
over all separated lists, with no rank-dependent constant. -/
noncomputable section
open LJ hiding phi
open Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

private lemma rank_estimate {η L δ M : ℝ} {U : Correction} {V : Finset Lattice}
    {z v : Patch} (h : Regular η L U) (norm : PlaneNorm η U δ) (hd : 0 ≤ δ)
    (sep : Apart η z (insert 0 V)) (hz : z 0 = 0) (hv : v 0 = 0) (hV : 0 ∉ V)
    (k : ℕ) (hm : 0 ≤ M) (speed : ∀ i ∈ V, ‖v i‖ ≤ M)
    (d e : Bool → Lattice → ℝ)
    (line : ∀ b i, Line (fun t : ℝ => cutoffAt k b (z+t • v) i) (d b i) (e b i))
    (good : ∀ b, ∀ p ∈ Set.Icc (0:ℝ) 1, Supported V (outsideCore k z) M
      (fun i => p*cutoffAt k b z i) (fun i => p*d b i) (fun i => p*e b i))
    (agree : ∀ i ∈ V, ¬ outsideCore k z i → cutoffAt k false z i = cutoffAt k true z i) :
    let A := ∑ i ∈ V, if outsideCore k z i then δ*treeCharge V z i else 0
    ∃ a b, Line (fun t : ℝ => phi U V k (z+t • v)) a b ∧
      |a| ≤ 10*M*A ∧ |b| ≤ 144*M^2*A := by
  intro A
  have pay := root_charges norm hd hm hz hV sep speed
  refine rank_variations h sep hz hv hV k d e line _ _ ?_
  intro p hp
  exact coefficients hm pay (good false p hp) (good true p hp)
    (fun i hi ni => congrArg (p*·) (agree i hi ni))

theorem phi_line {η B : ℝ} (he : 0 < η) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L δ : ℝ} {U : Correction}, Regular η L U →
      PlaneNorm η U δ → 0 ≤ δ → ∀ (k : ℕ) (z v : Patch) (D : ℝ),
      let V := offsets (B*2^k)
      z 0 = 0 → v 0 = 0 → Apart η z (insert 0 V) → 0 ≤ D → (∀ i ∈ V, ‖v i‖ ≤ D) →
      ∃ a b, Line (fun t : ℝ => phi U V k (z+t • v)) a b ∧
        |phi U V k z| ≤ C*δ*(1/16:ℝ)^k ∧
        |a| ≤ C*δ*(1/16:ℝ)^k*D ∧ |b| ≤ C*δ*(1/16:ℝ)^k*D^2 := by
  obtain ⟨K,hk,coeff⟩ := profile_pair
  obtain ⟨T,ht,tree⟩ := tree_charge he hb
  let C := siteCost B + 144*K^2*T
  have kp := zero_lt_one.trans_le hk
  have tp := zero_lt_one.trans_le ht
  have base : 1 ≤ siteCost B := le_add_of_nonneg_right (by positivity)
  have cs : siteCost B ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,base.trans cs,?_⟩
  intro L δ U reg norm hd k z v D V hz hv sep dp speed
  obtain ⟨d,e,line,good,agree⟩ := coeff k V z v D dp speed
  have bd (i) (hi : i ∈ V) : ‖v i‖ ≤ K*D :=
    (speed i hi).trans (le_mul_of_one_le_left dp hk)
  have nz : 0 ∉ V := by simp [V,offsets_iff]
  obtain ⟨a,b,jet,fa,fb⟩ := rank_estimate reg norm hd sep hz hv nz k (by positivity)
    bd d e line good agree
  have pay : (∑ i ∈ V, if outsideCore k z i then δ*treeCharge V z i else 0) ≤
      δ*(T*(1/16:ℝ)^k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (tree k z fun i mi j mj => sep i (mem_insert_of_mem mi) j (mem_insert_of_mem mj)) hd)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_ite,mul_zero]
    exact le_rfl
  refine ⟨a,b,jet,?_,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (dyadic_bound norm hd hz hb k sep).trans (by gcongr)
  · have ck : 10*K*T ≤ C := by
      unfold C
      linarith only [base,mul_le_mul_of_nonneg_right
        (show 10*K ≤ 144*K^2 by nlinarith) tp.le]
    calc
      _ ≤ 10*(K*D)*(δ*(T*(1/16:ℝ)^k)) :=
        fa.trans (mul_le_mul_of_nonneg_left pay (by positivity))
      _ = 10*K*T*δ*(1/16:ℝ)^k*D := by ring
      _ ≤ _ := by gcongr
  have ck : 144*K^2*T ≤ C := le_add_of_nonneg_left (zero_le_one.trans base)
  calc
    _ ≤ 144*(K*D)^2*(δ*(T*(1/16:ℝ)^k)) :=
      fb.trans (mul_le_mul_of_nonneg_left pay (by positivity))
    _ = 144*K^2*T*δ*(1/16:ℝ)^k*D^2 := by ring
    _ ≤ _ := by gcongr

end Orient.Vib.Mod
