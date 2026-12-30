import SunHu.LocalLimit

/-! A quadratic bound for each bounded square, sufficient for the
sectorwise domination in §9.2. The coefficient of k² is adjustable. -/
open LJ LJ.Local LJ.Low Finset Real
noncomputable section
namespace SunHu.Spec
variable {q k : ℕ}

theorem pairs {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Fin k → ι) :
    (k:ℝ)^2 ≤ (Fintype.card ι:ℝ)*
      (∑ i, ∑ j, if f j = f i then (1:ℝ) else 0) := by
  let c (a : ι) := ((univ.filter fun j => f j = a).card:ℝ)
  have h : ∑ a, c a = (k:ℝ) := by
    simpa [c] using sum_fiberwise univ f (fun _ => (1:ℝ))
  have p : ∑ i, c (f i) = ∑ a, c a^2 := by
    rw [←sum_fiberwise univ f]
    apply sum_congr rfl
    intro a _
    rw [sum_congr rfl (fun i h => congrArg c (mem_filter.mp h).2),sum_const,nsmul_eq_mul]
    exact (_root_.sq (c a)).symm
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) c
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,h] at e
  rw [←p] at e
  simpa only [sum_boole,c] using e

theorem bins {z : Plane} {L : ℝ} {x : Fin k → Plane} (hl : 0 < L)
    (hp : 0 < (q:ℝ)) (inside : ∀ i, x i ∈ Local.square z L) :
    ∃ f : Fin k → (Fin 2 → Fin q), ∀ i j, f j = f i → ‖x i-x j‖ ≤ 2*L/q := by
  let u := fun i (a : Fin 2) => (x i a-z a)*q/L
  have p (i a) : 0 ≤ u i a :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (inside i a).1) hp.le) hl.le
  have b (i a) : u i a < q := by
    unfold u
    rw [div_lt_iff₀ hl]
    linarith [mul_lt_mul_of_pos_right (inside i a).2 hp]
  let f := fun i a => (⟨⌊u i a⌋₊,(Nat.floor_lt (p i a)).mpr (b i a)⟩ : Fin q)
  refine ⟨f,?_⟩
  have d (i j) (e : f j = f i) (a : Fin 2) : x i a-x j a ≤ L/q := by
    have c : ⌊u j a⌋₊ = ⌊u i a⌋₊ := congrArg Fin.val (congrFun e a)
    have l := Nat.floor_le (p j a)
    rw [c] at l
    have g : u i a - u j a < 1 := by linarith [Nat.lt_floor_add_one (u i a)]
    unfold u at g
    rw [←sub_div,div_lt_iff₀ hl] at g
    rw [le_div_iff₀ hp]
    linarith
  intro i j h
  have g (a : Fin 2) : ((x i-x j) a)^2 ≤ (L/q)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨d i j h a,d j i h.symm a⟩) 2
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [norm_sq_coord,mul_div_assoc,mul_pow]
  linarith [g 0,g 1,sq_nonneg (L/(q:ℝ))]




theorem stable (p : Powers) (z : Plane) {L : ℝ} (hl : 0 < L) {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ x : Fin k → Plane, Function.Injective x →
      (∀ i, x i ∈ Local.square z L) →
      u*k^2 - B*k ≤ Gen.energy p.m p.n x := by
  obtain ⟨D,hD,l⟩ := GB.V_ge p.n_gt p.hm
  let A := (D+2*u)*(2*L)^2
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨r,hr,high⟩ := GB.V_big p.n_gt p.hm A
  obtain ⟨q,b⟩ := exists_nat_gt (2*L/min 1 r)
  have m : 0 < min 1 r := lt_min one_pos hr
  have qp : 0 < (q:ℝ) := (by positivity : 0 < 2*L/min 1 r).trans b
  have t : 2*L/q < min 1 r := by
    rw [div_lt_iff₀ qp]
    linarith [(div_lt_iff₀ m).mp b]
  let R := (D+2*u)*(q:ℝ)^2
  have rp : 0 < R := by unfold R; positivity
  have short (d : ℝ) (hd : 0 < d) (he : d ≤ 2*L/q) : R ≤ Gen.V p.m p.n d := by
    have f := lt_min_iff.mp (he.trans_lt t)
    apply le_trans _ (high _ hd f.2.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hd f.1.le
      (neg_le_neg p.n_gt.le)) ha.le)
    rw [Real.rpow_neg hd.le,Real.rpow_two,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le he 2) rp.le).trans
    exact le_of_eq (by unfold R A; field_simp)
  refine ⟨R/2,half_pos rp,?_⟩
  intro k x inj inside
  obtain ⟨f,e⟩ := bins hl qp inside
  have pt (i j : Fin k) : R * (if f j = f i then (1:ℝ) else 0) - D -
      R*(if j = i then 1 else 0) ≤ p.potential ‖x i-x j‖ := by
    have v : -D ≤ p.potential ‖x i-x j‖ := (neg_le_neg
      (mul_le_of_le_one_right hD.le (dcy_le_one p.n_pos.le _))).trans (l _)
    by_cases g : j = i
    · subst j
      simpa only [ite_true,mul_one] using (by linarith : R-D-R ≤ p.potential ‖x i-x i‖)
    rw [ite_eq_right g]
    split
    next eq =>
      have dt := norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne (Ne.symm g)))
      unfold Powers.potential
      linarith [short _ dt (e i j eq)]
    next => linarith
  have g := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => pt i j))
  simp only [sum_sub_distrib,←mul_sum,Finset.sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at g
  have a := pairs f
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at a
  rw [←HF_energy p.n_gt p.hm,HF]
  unfold R Powers.potential at g
  unfold R
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ D+2*u by positivity)]

end SunHu.Spec

