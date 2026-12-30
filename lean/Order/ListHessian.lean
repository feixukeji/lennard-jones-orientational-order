import Order.ProductEstimate
import Order.ShieldCharge
import Order.ListSecond

/-! Uniform control of the second variation in the displacement of a
correction list. The bound applies everywhere on the displacement space,
including configurations where the shifted list has a collision. -/
noncomputable section
open LJ hiding phi
open Filter Real Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

def shielded (a : Params) (U : Correction) (l : ℝ) (k : ℕ) (q : Patch) :=
  let V := offsets (listRadius a*2^k)
  shield a V (triPoint l) q * phi U V k (triPoint l + (√a.β)⁻¹ • q)

private lemma unsupported {a : Params} {l : ℝ} (m : Margin a l) (U : Correction) (k : ℕ)
    (q v : Patch)
    (fail : ¬ Apart a.η (triPoint l + (√a.β)⁻¹ • q)
      (insert 0 (offsets (listRadius a*2^k)))) :
    deriv (deriv (fun t : ℝ => shielded a U l k (q+t • v))) 0 = 0 := by
  have p := shield_off m (offsets (listRadius a*2^k)) (x := (0:ℝ))
    (q := fun t : ℝ => q+t • v) (fun i => by simp only [Pi.add_apply,Pi.smul_apply]; fun_prop)
    (by simpa using fail)
  have zero : (fun t : ℝ => shielded a U l k (q+t • v)) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) :=
    p.mono fun t ht => mul_eq_zero_of_left ht _
  exact ((Line.const 0).congr zero).second.deriv

theorem shielded_supported {B η τ ρ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ)
    (hr : 4/63 ≤ ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a : Params} {l L δ : ℝ} {U : Correction}, Margin a l →
      a.η = η → a.pairTol = τ → listRadius a = B →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (z₀ q v : Patch) (D : ℝ), let V := offsets (B*2^k)
      z₀ 0 = 0 → q 0 = 0 → v 0 = 0 → 0 < D →
      (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      (∀ i ∈ insert 0 V, ∀ j ∈ insert 0 V, i ≠ j → l ≤ ‖z₀ i-z₀ j‖) →
      Apart a.η (z₀+(√a.β)⁻¹ • q) (insert 0 V) →
      |deriv (deriv (fun t : ℝ => shield a V z₀ (q+t • v) *
        phi U V k (z₀+(√a.β)⁻¹ • (q+t • v)))) 0| ≤
        A*δ/a.β*ρ^k*D^2 := by
  obtain ⟨C,hc,ph⟩ := phi_line he hb
  obtain ⟨K,hk,sh⟩ := shield_rate_at hb he ht hr
  have rp : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  have pc := zero_lt_one.trans_le hc
  have pk := zero_lt_one.trans_le hk
  refine ⟨4*K*C,by positivity,?_⟩
  intro a l L δ U m eta tol rad reg norm hd k z₀ q v D V zero hq hv dp bd gap sep
  subst η τ B
  let s := (√a.β)⁻¹
  let z := z₀+s • q
  have bp := m.beta
  have sp : 0 < s := by unfold s; positivity
  have hz : z 0 = 0 := by simp [z,hq,zero]
  have dv (i) (hi : i ∈ V) : ‖(s • v) i‖ ≤ s*D := by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg sp.le]
    exact mul_le_mul_of_nonneg_left (bd _ (mem_insert_of_mem hi)) sp.le
  obtain ⟨d,e,line,val,first,second⟩ := sh m rfl rfl k z₀ q v D gap dp bd
  obtain ⟨u,w,jet,base,x,y⟩ := ph reg norm hd k z (s • v) (s*D) hz
    (by simp [hv]) sep (by positivity) dv
  have eq : (fun t : ℝ => shield a V z₀ (q+t • v) * phi U V k (z₀+(√a.β)⁻¹ • (q+t • v))) =
      fun t : ℝ => shield a V z₀ (q+t • v) * phi U V k (z+t • (s • v)) := by
    funext t
    dsimp only [z,s]
    rw [smul_add,smul_comm (√a.β)⁻¹ t,add_assoc]
  rw [eq,(line.mul jet).second.deriv,zero_smul,add_zero,zero_smul,add_zero]
  refine (product_estimate hk hc hd (by positivity) (mul_nonneg sp.le dp.le)
    (pow_le_pow_left₀ (by norm_num) (show 1/16 ≤ ρ by linarith) k)
    val first second base x y).trans_eq ?_
  unfold s
  rw [mul_pow,inv_pow,sq_sqrt bp.le]
  ring

theorem shielded_second {B η τ ρ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ)
    (hr : 4/63 ≤ ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a : Params} {l L δ : ℝ} {U : Correction}, Margin a l →
      a.η = η → a.pairTol = τ → listRadius a = B →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (q v : Patch) (D : ℝ), q 0 = 0 → v 0 = 0 → 0 < D →
      (∀ i ∈ insert 0 (offsets (B*2^k)), ‖v i‖ ≤ D) →
      |deriv (deriv (fun t : ℝ => shielded a U l k (q+t • v))) 0| ≤
        A*δ/a.β*ρ^k*D^2 := by
  obtain ⟨A,ha,H⟩ := shielded_supported hb he ht hr
  refine ⟨A,ha,?_⟩
  intro a l L δ U m eta tol rad reg norm hd k q v D hq hv dp bd
  subst B
  by_cases sep : Apart a.η (triPoint l+(√a.β)⁻¹ • q) (insert 0 (offsets (listRadius a*2^k)))
  · refine H m eta tol rfl reg norm hd k (triPoint l) q v D (by simp [triPoint]) hq hv dp bd ?_ sep
    intro i _ j _ ne
    rw [triPoint_sub]
    exact tri_le (sub_ne_zero.mpr ne) _
  rw [unsupported m U k q v sep,abs_zero]
  have := m.beta
  have : 0 < ρ := by linarith
  positivity

theorem correction_hessian {B η τ ρ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ)
    (hr : 4/63 ≤ ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a : Params} {l L δ : ℝ} {U : Correction}, Margin a l →
      a.η = η → a.pairTol = τ → listRadius a = B →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) {M : ℕ} (i : Sites M) (u v : Field M),
      ∃ d ∈ insert 0 (offsets (B*2^k)),
        |D₂ (fun w => remainder a U l k (relative i w)) u v v| ≤
          A*δ/a.β*ρ^k*‖relative i v d‖^2 := by
  obtain ⟨A,pos,bound⟩ := shielded_second hb he ht hr
  refine ⟨A,pos,?_⟩
  intro a l L δ U m eta tol rad reg norm hd k M i u v
  obtain ⟨d,mem,big⟩ := (insert 0 (offsets (B*2^k))).exists_max_image
    (fun j => ‖relative i v j‖) (insert_nonempty _ _)
  refine ⟨d,mem,?_⟩
  rw [list_second m reg,abs_neg]
  let r := ‖relative i v d‖
  let F := fun D : ℝ => A*δ/a.β*ρ^k*D^2
  have c : Continuous F := by unfold F; fun_prop
  apply ge_of_tendsto (c.continuousWithinAt (x := r) (s := Set.Ioi r))
  filter_upwards [self_mem_nhdsWithin] with D hD
  have lt : r < D := hD
  exact bound m eta tol rad reg norm hd k (relative i u) (relative i v) D
    (by simp [relative,at_zero]) (by simp [relative,at_zero])
    ((norm_nonneg _).trans_lt lt) fun j hj => (big j hj).trans lt.le

end Orient.Vib.Mod
