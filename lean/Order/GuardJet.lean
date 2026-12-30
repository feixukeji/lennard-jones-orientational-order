import Order.MovingShield
import Order.GuardRate
import Order.LinearList

/-! Joint derivatives of the correction after separating the affine
function of the displacement. The reference patch may vary in any
direction. At a collision of the displaced patch the product vanishes
in a neighbourhood, so no derivative of the insertion law is needed. -/
noncomputable section
open LJ hiding phi
open Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

lemma product_first {K C δ t D f d g u : ℝ}
    (hk : 1 ≤ K) (hc : 1 ≤ C) (hd : 0 ≤ δ) (ht : 0 ≤ t) (hD : 0 ≤ D)
    {s : ℝ} (le : s ≤ t)
    (hf : |f| ≤ 1) (h₁ : |d| * s ≤ K*t*D)
    (hg : |g| ≤ C*δ*s) (hu : |u| ≤ C*δ*s*D) :
    |d*g+f*u| ≤ 2*K*C*δ*t*D := by
  have cp := zero_le_one.trans hc
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have x := mul_le_mul_of_nonneg_left hg (abs_nonneg d)
  have y := mul_le_mul hf hu (abs_nonneg _) zero_le_one
  have z := mul_le_mul_of_nonneg_left (le.trans (le_mul_of_one_le_left ht hk))
    (show 0 ≤ C*δ*D by positivity)
  linarith only [x,y,z,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C*δ by positivity)]

set_option maxHeartbeats 950000 in
theorem guarded_line {η τ B : ℝ} (he : 0 < η) (ht : 0 < τ) (hb : 0 ≤ B) :
    ∃ A ≥ (1:ℝ), ∀ {a : Params} {l L δ : ℝ} {U : Correction},
      Margin a l → a.η = η → a.pairTol = τ → 1 ≤ a.β →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (z q u v : Patch) (D : ℝ), let V := offsets (B*2^k)
      z 0 = 0 → q 0 = 0 → u 0 = 0 → v 0 = 0 → Apart l z (insert 0 V) →
      0 < D → (∀ i ∈ insert 0 V, ‖u i‖ ≤ D) → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      let P := A*δ*(4/63:ℝ)^k
      ∃ d e, Line (fun t : ℝ => guarded a U V k (z+t • u) (q+t • v)) d e ∧
        |guarded a U V k z q| ≤ P ∧ |d| ≤ P*D ∧ |e| ≤ P*D^2 := by
  obtain ⟨K,m,hk,shift⟩ := moving_shield_line he ht
  obtain ⟨H,hh,growth⟩ := guard_growth hb hk m
  obtain ⟨C,hc,jet⟩ := phi_line he hb
  have big : 1 ≤ H*C := one_le_mul_of_one_le_of_one_le hh hc
  have cp := zero_lt_one.trans_le hc
  have hp := zero_lt_one.trans_le hh
  refine ⟨16*H*C,by linarith only [big],?_⟩
  intro a l L δ U mar eta tol hβ reg norm hd k z q u v D V hz hq hu hv sep dp du dv P
  subst η τ
  let r := (√a.β)⁻¹
  let Z := z + r • q
  let W := u + r • v
  have p : 0 ≤ P := by unfold P; positivity
  rcases em (Apart a.η Z (insert 0 V)) with live|fail
  · have small : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr hβ)
    have nn : 0 ≤ r := by unfold r; positivity
    have speed (i) (hi : i ∈ V) : ‖W i‖ ≤ 2*D := by
      simp only [W,Pi.add_apply,Pi.smul_apply,two_mul]
      refine (norm_add_le _ _).trans (add_le_add (du _ (mem_insert_of_mem hi)) ?_)
      rw [norm_smul,Real.norm_of_nonneg nn]
      exact (mul_le_of_le_one_left (norm_nonneg _) small).trans (dv _ (mem_insert_of_mem hi))
    obtain ⟨l₁,l₂,line,val,first,second⟩ := jet reg norm hd k Z W (2*D)
      (by simp [Z,hz,hq]) (by simp [W,hu,hv]) live (by positivity) speed
    obtain ⟨d,e,cut,db,eb⟩ := shift mar rfl rfl hβ V z q u v D sep dp du dv
    obtain ⟨one,two⟩ := growth k D dp
    have f : |shield a V z q| ≤ 1 := by
      obtain ⟨S,_,_,prod⟩ := shield_factors V
      rw [prod]
      refine (abs_of_nonneg (prod_nonneg fun _ _ => (step_unit _).1)).trans_le ?_
      exact prod_le_one₀ (fun _ _ => (step_unit _).1) (fun _ _ => (step_unit _).2)
    have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num : (1:ℝ)/16 ≤ 4/63) k
    have b₁ : |d| * (1/16:ℝ)^k ≤ H*(4/63:ℝ)^k*(2*D) :=
      ((mul_le_mul_of_nonneg_right db (by positivity)).trans one).trans
        (mul_le_mul_of_nonneg_left (by linarith only [dp]) (by positivity))
    have b₂ : |e| * (1/16:ℝ)^k ≤ H*(4/63:ℝ)^k*(2*D)^2 :=
      ((mul_le_mul_of_nonneg_right eb (by positivity)).trans two).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le (by linarith only [dp]) 2) (by positivity))
    refine ⟨_,_,(cut.mul line).congr (.of_forall fun t => ?_),?_,?_,?_⟩
    · simp only [guarded,Z,W,r,smul_add,smul_comm (√a.β)⁻¹ t]
      congr 2
      abel
    · rw [guarded,abs_mul]
      refine (mul_le_mul f val (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith only [hc,hh]) hd)
        le (by positivity) (by positivity)
    · simp only [zero_smul,add_zero]
      refine (product_first hh hc hd (by positivity) (by positivity) le f b₁ val first).trans ?_
      unfold P
      linarith only [show 0 ≤ H*C*δ*(4/63:ℝ)^k*D by positivity]
    simp only [zero_smul,add_zero]
    exact (product_estimate hh hc hd (by positivity) (by positivity) le f b₁ b₂ val first second).trans_eq
      (by unfold P; ring)
  have vanish := joint_off mar (x := (0:ℝ)) (z := fun t : ℝ => z+t • u)
    (q := fun t : ℝ => q+t • v) (V := V) (by simpa using sep)
    (fun i => by simp only [Pi.add_apply,Pi.smul_apply]; fun_prop)
    (fun i => by simp only [Pi.add_apply,Pi.smul_apply]; fun_prop) (by simpa [Z,r] using fail)
  refine ⟨0,0,(Line.const 0).congr (vanish.mono fun t h => mul_eq_zero_of_left h _),?_,
    by rw [abs_zero]; positivity,by rw [abs_zero]; positivity⟩
  have off : shield a V z q = 0 := by simpa using vanish.self_of_nhds
  rwa [guarded,off,zero_mul,abs_zero]

end Orient.Vib.Mod
