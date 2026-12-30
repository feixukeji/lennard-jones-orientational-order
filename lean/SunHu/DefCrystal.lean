import SunHu.DefTail
import LJLocal.StatementGenMin

/-! Periodic energy and packing in the unit reference coordinates of
§4.1. All self images except the diagonal remain in the energy. -/
open LJ LJ.Low Real MeasureTheory Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect.Kernel

variable {p : Powers} {M r : ℝ} {ι : Type}

def lift (M : ℝ) (x : ι → Plane) (a : ι × Index) := x a.1 + triHom M a.2

def energy [Fintype ι] (p : Powers) (M ℓ : ℝ) (x : ι → Plane) :=
  1/2 * pair (periodized (fun z => p.potential (ℓ*‖z‖)) (triHom M)) x (fun _ => 1)

def power [Fintype ι] (q M : ℝ) (x : ι → Plane) :=
  1/2 * pair (periodized (fun z => ‖z‖^(-q)) (triHom M)) x (fun _ => 1)

theorem summable_shift (mp : 0 < M) {s : ℝ} (h : 2 < s) (z : Plane) :
    Summable (fun d => dcy s (z+triHom M d)) := by
  apply (summable_dcy mp h (-z)).congr
  intro d
  rw [show -z-triPoint M d = -(z+triPoint M d) by abel,dcy_neg]
  rfl

theorem nonzero_shift {x : ι → Plane} (sp : Separated (lift M x) r)
    {i j : ι} {d : Index} (a : (i,d) ≠ (j,0)) :
    r < ‖x i-x j + triHom M d‖ := by
  have t := sp _ _ a
  simp only [lift,map_zero,add_zero,dist_eq_norm] at t
  rw [show x i-x j + triHom M d = x i+triHom M d-x j by abel]
  exact t

theorem shifted_power (mp : 0 < M) {x : ι → Plane} (sp : Separated (lift M x) r)
    (rp : 0 < r) {s : ℝ} (h : 2 < s) (i j : ι) :
    Summable (fun d => ‖x i-x j + triHom M d‖^(-s)) := by
  have p := (by linarith : 0 < s)
  obtain ⟨C,c,k⟩ := pow_le_dcy rp p.le le_rfl
  apply Summable.of_norm_bounded ((summable_shift mp h (x i-x j)).mul_left C)
  intro d
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x i-x j + triHom M d‖^(-s))]
  by_cases e : (i,d) = (j,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [map_zero,add_zero,sub_self,norm_zero,Real.zero_rpow (neg_ne_zero.mpr p.ne')]
    exact mul_nonneg c (dcy_pos _ _).le
  · exact k _ (nonzero_shift sp e).le

theorem shifted_potential (p : Powers) (mp : 0 < M) {x : ι → Plane}
    (sp : Separated (lift M x) r) (rp : 0 < r) {l : ℝ} (lp : 0 < l) (i j : ι) :
    Summable (fun d => p.potential (l*‖x i-x j + triHom M d‖)) := by
  have e (y : Plane) : p.potential (l*‖y‖) =
      ((p.n*l^(-p.m))*‖y‖^(-p.m) - (p.m*l^(-p.n))*‖y‖^(-p.n))/(p.m-p.n) := by
    simp only [Powers.potential,Gen.V,mul_rpow lp.le (norm_nonneg _),mul_assoc]
  simp_rw [e]
  exact (((shifted_power mp sp rp (p.n_gt.trans p.hm) i j).mul_left _).sub
    ((shifted_power mp sp rp p.n_gt i j).mul_left _)).div_const _

theorem energy_split [Fintype ι] (p : Powers) (mp : 0 < M) {x : ι → Plane}
    (sp : Separated (lift M x) r) (rp : 0 < r) {t : ℝ} (tp : 0 < t) :
    energy p M (p.ell t) x =
      t*energy p M p.a x + p.ct t*power p.m M x := by
  let K := fun l : ℝ => periodized (fun z => p.potential (l*‖z‖)) (triHom M)
  let W := periodized (fun z => ‖z‖^(-p.m)) (triHom M)
  have e (i j) : K (p.ell t) (x i) (x j) =
      t*K p.a (x i) (x j)+p.ct t*W (x i) (x j) := by
    unfold K W periodized
    simp_rw [p.split_potential tp (norm_nonneg _)]
    rw [Summable.tsum_add ((shifted_potential p mp sp rp p.a_pos i j).mul_left _)
      ((shifted_power mp sp rp (p.n_gt.trans p.hm) i j).mul_left _),
      tsum_mul_left,tsum_mul_left]
  unfold energy power
  change 1/2 * pair (K (p.ell t)) x _ = _
  simp only [pair,field,one_mul,e,sum_add_distrib,←mul_sum,K,W]
  ring


variable [Fintype ι]

theorem drop_diagonal {x : ι → Plane} (sp : Separated (lift M x) r)
    (rp : 0 < r) {H W : Plane → ℝ} (zero : W 0 = 0)
    (low : ∀ z, z ≠ 0 → H z ≤ W z)
    (hs : ∀ z, Summable (fun d => H (z+triHom M d)))
    (ws : ∀ i j, Summable (fun d => W (x i-x j+triHom M d))) :
    pair (periodized H (triHom M)) x (fun _ => 1) ≤
      pair (periodized W (triHom M)) x (fun _ => 1) + Fintype.card ι*H 0 := by
  have term (j i : ι) (_ : i ∈ (univ : Finset ι)) :
      periodized H (triHom M) (x i) (x j) ≤
        periodized W (triHom M) (x i) (x j) + (if i=j then H 0 else 0) := by
    let δ := fun d : Index => if d = 0 then (if i=j then H 0 else 0) else 0
    have d0 : Summable δ := summable_of_ne_finset_zero (s:={0})
      (fun d hd => ite_eq_right (by simpa using hd))
    have dz : (∑' d, δ d) = if i = j then H 0 else 0 := by simp [δ]
    have e (d) : H (x i-x j+triHom M d) ≤ W (x i-x j+triHom M d) + δ d := by
      by_cases k : (i,d) = (j,0)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
        simp [δ,zero]
      have z : δ d = 0 := by
        unfold δ
        split
        next h => exact ite_eq_right (fun a => k (Prod.ext a h))
        next => rfl
      rw [z,add_zero]
      exact low _ (norm_pos_iff.mp (rp.trans (nonzero_shift sp k)))
    have t := (hs (x i-x j)).tsum_le_tsum e ((ws i j).add d0)
    rw [(ws i j).tsum_add d0,dz] at t
    exact t
  have a (j) (_ : j ∈ (univ : Finset ι)) :
      field (periodized H (triHom M)) x (fun _ => 1) (x j) ≤
      field (periodized W (triHom M)) x (fun _ => 1) (x j)+H 0 := by
    simpa [field,sum_add_distrib] using sum_le_sum (term j)
  simpa [pair,sum_add_distrib] using sum_le_sum a

theorem Minor.power_bound (u : Minor p) (mp : 0 < M) {x : ι → Plane}
    (sp : Separated (lift M x) r) (rp : 0 < r) :
    pair (u.K M) x (fun _ => 1) - (p.k₀-Gen.Z p.m)*Fintype.card ι ≤ 2*power p.m M x := by
  have e := drop_diagonal sp rp (W:=fun z => ‖z‖^(-p.m))
    (by simp [Real.zero_rpow (neg_ne_zero.mpr p.m_pos.ne')])
    u.lower (u.summable mp) (shifted_power mp sp rp (p.n_gt.trans p.hm))
  rw [u.value] at e
  unfold K power
  linarith


theorem sharp_ground (mp : 0 < M) {x : ι → Plane} (sp : Separated (lift M x) r)
    (rp : 0 < r) {H : Plane → ℝ} (h : Gen.IsSharpMinorant p.m p.n H) :
    p.e*Fintype.card ι ≤ energy p M p.a x := by
  let G := fun z : Plane => H (p.a • z)
  have g : PSD (fun x y => G (x-y)) := by
    intro κ _ y w
    have q := radial_psd h.1 _ (fun j => p.a • y j) w
    simpa only [pair,field,←smul_sub,G] using q
  obtain ⟨C,v⟩ := h.2.2.2.2.1
  have a := p.a_pos
  have n := p.n_gt
  have sm (z) : Summable (fun d => G (z+triHom M d)) := by
    apply Summable.of_norm_bounded
      ((summable_shift (M:=p.a*M) (mul_pos a mp) n (p.a • z)).mul_left C)
    intro d
    have q : triHom (p.a*M) d = p.a • triHom M d := by
      ext i
      fin_cases i <;> simp [triHom,triPoint] <;> ring
    rw [q,←smul_add,Real.norm_eq_abs]
    exact v _
  have le (z : Plane) (ne : z ≠ 0) : G z ≤ p.potential (p.a*‖z‖) := by
    have t := h.2.1 _ (smul_ne_zero a.ne' ne)
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos a] at t
    exact t
  have zero : p.potential (p.a*‖(0:Plane)‖) = 0 := by
    simp [Powers.potential,Gen.V,Real.zero_rpow (neg_ne_zero.mpr p.m_pos.ne'),
      Real.zero_rpow (neg_ne_zero.mpr p.n_pos.ne')]
  have z : G 0 = -2*p.e := by rw [show G 0 = H 0 by simp [G]];exact h.2.2.1
  have k := drop_diagonal sp rp (W:=fun z => p.potential (p.a*‖z‖)) zero
    le sm (shifted_potential p mp sp rp p.a_pos)
  rw [z] at k
  have m := period_psd g sm _ x (fun _ => 1)
  unfold energy
  linarith

open scoped FourierTransform in
theorem minor_exists (p : Powers) (e : Gen.PureMinorants) : Nonempty (Minor p) := by
  obtain ⟨H,a,low,⟨C,c⟩,_,_,z,q⟩ := e (p.m/2) (by linarith [p.hm,p.hn])
  rw [Real.fourier_eq'] at q
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_smul,integral_complex_ofReal,Complex.ofReal_inj,two_mul,add_halves] at q
  rw [show 2*(p.m/2) = p.m by ring] at z
  simp_rw [show 2*(p.m/2) = p.m by ring] at low c
  refine ⟨⟨H,a,low,max C 1,lt_max_of_lt_right one_pos,?_,?_,?_⟩⟩
  · exact fun x => (c x).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (dcy_pos _ _).le)
  · rw [z,Powers.k₀]
    ring
  · exact q

end SunHu.Defect.Kernel
