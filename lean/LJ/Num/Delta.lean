import LJ.Num.Far

/-! `Certificate.bijective` and the distance between the exact solution and the reference lists. -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (b h Node X CardinalData K S Scoords Q D Q_pos densityBound kernelEnvelope
  cardinal positiveData residues nodeWeight allNodeWeight Sbound)
open LJ (data1 data2 extras Hf Hf' T1 T1' T2 T2' sys rhs trunc truncFun Top Pop tailSum tailBound
  jet)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkEnv

set_option linter.unusedSectionVars false
variable [LJ.Pot] [PotB] [PotOk]

/-! ### Coordinates of the finite block -/

noncomputable def Rx : X →ₗ[ℝ] Fv where
  toFun x k := x (coord k)
  map_add' _ _ := by funext k; rfl
  map_smul' _ _ := by funext k; rfl

noncomputable def Ex : Fv →ₗ[ℝ] X where
  toFun w := ∑ k : Fin 276, w k • lp.single (E := fun _ : Node × Bool => ℝ) 1 (coord k) 1
  map_add' a c := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

lemma Ex_apply (w : Fv) (ni : Node × Bool) :
    (Ex w) ni = ∑ k : Fin 276, if ni = coord k then w k else 0 := by
  change (∑ k : Fin 276, w k • lp.single (E := fun _ : Node × Bool => ℝ) 1 (coord k) 1 : X) ni = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply]
  split <;> simp

lemma coord_fin_inj : Function.Injective (fun k : Fin 276 => coord k) := fun a c hac =>
  Fin.ext (coord_inj hac)

lemma Ex_coord (w : Fv) (j : Fin 276) : (Ex w) (coord j) = w j := by
  rw [Ex_apply, Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro k _ hk
    exact if_neg fun hc => hk (coord_fin_inj hc).symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Rx_Ex (w : Fv) : Rx (Ex w) = w := by
  funext j; exact Ex_coord w j

lemma coord_le (k : Fin 276) : (coord k).1.val ≤ 276 :=
  (nodeNat_le_iff _).mpr (by have := k.isLt; omega)

lemma exists_coord {ni : Node × Bool} (h : ni.1.val ≤ 276) : ∃ k : Fin 276, coord k = ni := by
  obtain ⟨⟨n, hn⟩, i⟩ := ni
  obtain ⟨j, hj⟩ := exists_nodeNat hn.1 hn.2
  have hj' : j < 138 := (nodeNat_le_iff j).mp (by rw [hj]; exact h)
  refine ⟨⟨2 * j + (if i then 1 else 0), by split <;> omega⟩, ?_⟩
  have h1 : (2 * j + (if i then 1 else 0)) / 2 = j := by split <;> omega
  have h2 : decide ((2 * j + (if i then 1 else 0)) % 2 = 1) = i := by
    cases i <;> simp [Nat.add_mod]
  unfold coord
  simp only [h1, h2, Prod.mk.injEq, and_true]
  exact Subtype.ext hj

lemma Ex_Rx (x : X) : Ex (Rx x) = trunc 276 x := by
  refine lp.ext (funext fun ni => ?_)
  change (Ex (Rx x)) ni = truncFun 276 x ni
  unfold LJ.truncFun
  split
  · rename_i h
    obtain ⟨k, hk⟩ := exists_coord h
    rw [← hk, Ex_coord]; rfl
  · rename_i h
    rw [Ex_apply]
    refine Finset.sum_eq_zero fun k _ => if_neg fun hc => h ?_
    rw [hc]; exact coord_le k

lemma trunc_Ex (w : Fv) : trunc 276 (Ex w) = Ex w := by
  rw [← Ex_Rx, Rx_Ex]

lemma Rx_sub_trunc (x : X) : Rx (x - trunc 276 x) = 0 := by
  rw [← Ex_Rx, map_sub, Rx_Ex, sub_self]

lemma norm_Ex (w : Fv) : ‖Ex w‖ = n1 w := by
  rw [LJ.X_norm_tsum, tsum_eq_sum (s := Finset.univ.image (fun k : Fin 276 => coord k)),
    Finset.sum_image (fun a _ c _ h => coord_fin_inj h)]
  · exact Finset.sum_congr rfl fun k _ => by rw [Ex_coord]
  · intro ni hni
    rw [Ex_apply, abs_eq_zero]
    refine Finset.sum_eq_zero fun k _ => if_neg fun hc => hni ?_
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hc.symm⟩

lemma norm_trunc_eq (x : X) : ‖trunc 276 x‖ = n1 (Rx x) := by
  rw [← Ex_Rx, norm_Ex]

lemma norm_trunc_le (x : X) : ‖trunc 276 x‖ ≤ ‖x‖ :=
  LJ.norm_le_of_abs_le x _ (LJ.abs_truncFun_le 276 x)

lemma norm_sub_trunc_le (x : X) : ‖x - trunc 276 x‖ ≤ ‖x‖ := by
  refine LJ.norm_le_of_abs_le x _ (fun ni => ?_)
  have e : (x - trunc 276 x) ni = x ni - truncFun 276 x ni := rfl
  rw [e]
  unfold LJ.truncFun
  split
  · rw [sub_self, abs_zero]; exact abs_nonneg _
  · rw [sub_zero]

lemma n1_Rx_le (x : X) : n1 (Rx x) ≤ ‖x‖ := by
  rw [← norm_trunc_eq]; exact norm_trunc_le x

lemma Rx_S_Ex (w : Fv) : Rx (S (Ex w)) = Dlin w := by
  funext i
  change (S (Ex w)) (coord i) = ∑ j : Fin 276, Dm i j * w j
  have e : Ex w = ∑ j : Fin 276, w j • lp.single (E := fun _ : Node × Bool => ℝ) 1 (coord j) 1 := rfl
  rw [e, map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma trunc_S_trunc (x : X) : trunc 276 (S (trunc 276 x)) = Ex (Dlin (Rx x)) := by
  rw [← Ex_Rx x, ← Ex_Rx (S (Ex (Rx x))), Rx_S_Ex]

/-! ### Numerical bounds for the library constants -/

lemma nodeWeight_le_aux (n : ℕ) (hn : n % 12 ∈ residues) : nodeWeight n ≤ 179 / 100 := by
  unfold OAI.SharpPlanar.nodeWeight
  have h1 := OAI.SharpPlanar.Q_lower n hn
  have h2 := OAI.SharpPlanar.D_abs_bound n hn
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma allNodeWeight_le : allNodeWeight ≤ 11 := by
  unfold OAI.SharpPlanar.allNodeWeight
  have h : ∀ a ∈ residues, nodeWeight a ≤ 179 / 100 := by
    intro a ha
    have h12 : a % 12 = a := by
      simp only [OAI.SharpPlanar.residues, Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    exact nodeWeight_le_aux a (by rw [h12]; exact ha)
  refine (Finset.sum_le_sum h).trans ?_
  have hc : residues.card = 6 := by decide
  rw [Finset.sum_const, hc]
  norm_num

lemma env_le (n : ℕ) : kernelEnvelope 0 n + kernelEnvelope 1 n ≤
    37 * Real.exp (-(1877 / 10000) * n) := by
  have h : ∀ k : ℕ, kernelEnvelope k n ≤
      29 / 10 * (1173 / 100) ^ k * Real.exp (-(1877 / 10000) * (n : ℝ)) := by
    intro k
    rcases kernelEnvelope_le k (le_refl (n : ℝ)) with h | h
    · exact h
    · exact absurd h (not_lt.mpr (Nat.cast_nonneg n))
  have h0 := h 0
  have h1 := h 1
  rw [pow_zero, mul_one] at h0
  rw [pow_one] at h1
  have p := Real.exp_pos (-(1877 / 10000) * (n : ℝ))
  linarith

lemma geom_bound : (∑' n : ℕ, Real.exp (-(1877 / 10000) * n)) ≤ 6 ∧
    Summable (fun n : ℕ => Real.exp (-(1877 / 10000) * n)) := by
  set r : ℝ := Real.exp (-(1877 / 10000)) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r ≤ 5 / 6 := by
    have h : (6 : ℝ) / 5 ≤ Real.exp (1877 / 10000) := by
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
      norm_num
    rw [hr, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), inv_div]
    exact h
  have e : ∀ n : ℕ, Real.exp (-(1877 / 10000) * n) = r ^ n := by
    intro n
    rw [hr, ← Real.exp_nat_mul]; congr 1; ring
  have hr1 : r < 1 := by linarith
  refine ⟨?_, (summable_geometric_of_lt_one r0.le hr1).congr fun n => (e n).symm⟩
  rw [tsum_congr e, tsum_geometric_of_lt_one r0.le hr1, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma exp_tail_277 : Real.exp (-(1877 / 10000) * 277) ≤ (2 ^ 75 : ℝ)⁻¹ := by
  have e : -(1877 / 10000 : ℝ) * 277 = -(1877 / 10000 * 277) := by ring
  rw [e, Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have e2 : (2 : ℝ) ^ 75 = Real.exp (75 * Real.log 2) := by
    have : Real.exp ((75 : ℕ) * Real.log 2) = 2 ^ 75 := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simpa using this.symm
  rw [e2]
  refine Real.exp_le_exp.mpr ?_
  have := Real.log_two_lt_d9
  linarith

lemma Sbound_le : Sbound ≤ 1000000 := by
  unfold OAI.SharpPlanar.Sbound
  have hT : (∑' ni : Node × Bool, (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val)) ≤
      444 := by
    set g : ℕ × Bool → ℝ := fun p => 37 * Real.exp (-(1877 / 10000) * p.1) with hg
    have hgs : Summable g := by
      refine (summable_prod_of_nonneg (fun p => by rw [hg]; positivity)).mpr
        ⟨fun _ => Summable.of_finite, ?_⟩
      simpa only [hg, tsum_bool] using
        (geom_bound.2.mul_left 37).add (geom_bound.2.mul_left 37)
    have hgt : (∑' p : ℕ × Bool, g p) ≤ 444 := by
      rw [hgs.tsum_prod]
      simp only [hg, tsum_bool]
      rw [(geom_bound.2.mul_left 37).tsum_add (geom_bound.2.mul_left 37), tsum_mul_left]
      linarith [geom_bound.1]
    refine le_trans ?_ hgt
    refine Summable.tsum_le_tsum_of_inj (fun ni : Node × Bool => (ni.1.val, ni.2))
      (fun a c h => ?_) (fun _ _ => by rw [hg]; positivity) (fun ni => env_le _)
      OAI.SharpPlanar.pairEnvelope_summable hgs
    rw [Prod.ext_iff] at h ⊢
    exact ⟨Subtype.ext h.1, h.2⟩
  have hd := densityBound_le
  have hw := allNodeWeight_le
  have hd0 := OAI.SharpPlanar.densityBound_nonneg
  have hw0 := OAI.SharpPlanar.allNodeWeight_nonneg
  have h1 := mul_le_mul hw hd hd0 (by norm_num)
  refine (mul_le_mul h1 hT (tsum_nonneg fun _ =>
    add_nonneg (OAI.SharpPlanar.kernelEnvelope_nonneg _ _)
      (OAI.SharpPlanar.kernelEnvelope_nonneg _ _)) (by norm_num)).trans (by norm_num)

lemma tailSum_le : tailSum 276 ≤ 444 * (2 ^ 75 : ℝ)⁻¹ := by
  unfold LJ.tailSum
  set g : ℕ × Bool → ℝ := fun p => 37 * Real.exp (-(1877 / 10000) * ((p.1 + 277 : ℕ) : ℝ)) with hg
  have e : ∀ n : ℕ, Real.exp (-(1877 / 10000) * ((n + 277 : ℕ) : ℝ)) =
      Real.exp (-(1877 / 10000) * 277) * Real.exp (-(1877 / 10000) * n) := by
    intro n
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hs1 : Summable (fun n : ℕ => Real.exp (-(1877 / 10000) * ((n + 277 : ℕ) : ℝ))) :=
    (geom_bound.2.mul_left _).congr fun n => (e n).symm
  have hgs : Summable g := by
    refine (summable_prod_of_nonneg (fun p => by rw [hg]; positivity)).mpr
      ⟨fun _ => Summable.of_finite, ?_⟩
    simpa only [hg, tsum_bool] using (hs1.mul_left 37).add (hs1.mul_left 37)
  have hgt : (∑' p : ℕ × Bool, g p) ≤ 444 * (2 ^ 75 : ℝ)⁻¹ := by
    rw [hgs.tsum_prod]
    simp only [hg, tsum_bool]
    rw [(hs1.mul_left 37).tsum_add (hs1.mul_left 37), tsum_mul_left, tsum_congr e, tsum_mul_left]
    have h1 := exp_tail_277
    have h2 := geom_bound.1
    have h3 : 0 ≤ ∑' n : ℕ, Real.exp (-(1877 / 10000) * n) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    have h4 := mul_le_mul h1 h2 h3 (by positivity)
    linarith
  refine le_trans ?_ hgt
  have hfs := LJ.summable_tail 276
  -- restrict to the nodes beyond `276` and shift
  set s : Set (Node × Bool) := {ni | ¬ ni.1.val ≤ 276} with hsd
  have hsupp : (∑' ni : Node × Bool, if ni.1.val ≤ 276 then (0 : ℝ) else
        (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val)) =
      ∑' ni : s, (kernelEnvelope 0 ni.1.1.val + kernelEnvelope 1 ni.1.1.val) := by
    rw [tsum_subtype s (fun ni : Node × Bool =>
      kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val)]
    refine tsum_congr fun ni => ?_
    by_cases h : ni.1.val ≤ 276
    · rw [if_pos h, Set.indicator_of_notMem (by simpa [hsd] using h)]
    · rw [if_neg h, Set.indicator_of_mem (by simpa [hsd] using h)]
  rw [hsupp]
  refine Summable.tsum_le_tsum_of_inj (fun ni : s => (ni.1.1.val - 277, ni.1.2))
    (fun a c h => ?_) (fun _ _ => by rw [hg]; positivity) (fun ni => ?_)
    (OAI.SharpPlanar.pairEnvelope_summable.subtype s) hgs
  · have ha : 276 < a.1.1.val := by have := a.2; simp [hsd] at this; exact this
    have hc : 276 < c.1.1.val := by have := c.2; simp [hsd] at this; exact this
    rw [Prod.ext_iff] at h
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) h.2)
    have := h.1
    dsimp only at this
    omega
  · have hn : 276 < ni.1.1.val := by have := ni.2; simp [hsd] at this; exact this
    have e2 : ni.1.1.val - 277 + 277 = ni.1.1.val := by omega
    rw [hg]
    dsimp only
    rw [e2]
    exact env_le _

lemma tailBound_le : tailBound 276 ≤ 11 * 198 * (444 * (2 ^ 75 : ℝ)⁻¹) := by
  unfold LJ.tailBound
  have hd := densityBound_le
  have hw := allNodeWeight_le
  have hd0 := OAI.SharpPlanar.densityBound_nonneg
  have hT0 : 0 ≤ tailSum 276 := by
    unfold LJ.tailSum
    refine tsum_nonneg fun ni => ?_
    split
    · exact le_rfl
    · exact LJ.env_nonneg ni
  exact mul_le_mul (mul_le_mul hw hd hd0 (by norm_num)) tailSum_le hT0 (by norm_num)

/-! ### Invertibility -/

structure BlockOk (Ap Am : Fv →ₗ[ℝ] Fv) : Prop where
  p1 : ∀ y, Ap y - Dlin (Ap y) = y
  p2 : ∀ w, Ap (w - Dlin w) = w
  pn : ∀ y, n1 (Ap y) ≤ 34 * n1 y
  m1 : ∀ y, Am y + Dlin (Am y) = y
  m2 : ∀ w, Am (w + Dlin w) = w
  mn : ∀ y, n1 (Am y) ≤ 34 * n1 y

lemma blockOk_of_check (qs inv : String) (hq : checkQuad qs = true)
    (h : checkBlock qs inv = true) : ∃ Ap Am, BlockOk Ap Am := by
  unfold checkBlock at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hqr⟩, h1⟩, h2⟩ := h
  have ok := ctxOk_of_check qs hq hc
  have hqr' : ∀ k < 12, (qR k).pos = true := allUpto_spec hqr
  have hD : ∀ i < 276, ∀ k < 276,
      (aget (dMat (mkCtx (parseQuad qs))) (dimF * i + k)).Mem (Dm i k) :=
    fun i hi k hk => mem_dMat ok hqr' hi hk
  have i1 := invOk_of_check (eps := 1) (Or.inl rfl) hD h1
  have i2 := invOk_of_check (eps := -1) (Or.inr rfl) hD h2
  obtain ⟨A, a1, a2, a3⟩ := inverse_of_invOk i1
  obtain ⟨B, b1, b2, b3⟩ := inverse_of_invOk i2
  refine ⟨A, B, ⟨fun y => ?_, fun w => ?_, a3, fun y => ?_, fun w => ?_, b3⟩⟩
  · simpa using a1 y
  · simpa using a2 w
  · simpa using b1 y
  · simpa using b2 w

section V

variable (Ap Am : Fv →ₗ[ℝ] Fv)

noncomputable def uL : X × X →ₗ[ℝ] Fv :=
  (2 : ℝ)⁻¹ • (Ap.comp (Rx.comp (LinearMap.fst ℝ X X) + Rx.comp (LinearMap.snd ℝ X X)) +
    Am.comp (Rx.comp (LinearMap.fst ℝ X X) - Rx.comp (LinearMap.snd ℝ X X)))

noncomputable def wL : X × X →ₗ[ℝ] Fv :=
  (2 : ℝ)⁻¹ • (Ap.comp (Rx.comp (LinearMap.fst ℝ X X) + Rx.comp (LinearMap.snd ℝ X X)) -
    Am.comp (Rx.comp (LinearMap.fst ℝ X X) - Rx.comp (LinearMap.snd ℝ X X)))

noncomputable def Vlin : X × X →ₗ[ℝ] X × X :=
  (LinearMap.fst ℝ X X - (trunc 276).toLinearMap.comp (LinearMap.fst ℝ X X) +
      Ex.comp (uL Ap Am)).prod
    (LinearMap.snd ℝ X X - (trunc 276).toLinearMap.comp (LinearMap.snd ℝ X X) +
      Ex.comp (wL Ap Am))

lemma Vlin_apply (y : X × X) : Vlin Ap Am y =
    (y.1 - trunc 276 y.1 + Ex (uL Ap Am y), y.2 - trunc 276 y.2 + Ex (wL Ap Am y)) := rfl

lemma uL_apply (y : X × X) : uL Ap Am y =
    (2 : ℝ)⁻¹ • (Ap (Rx y.1 + Rx y.2) + Am (Rx y.1 - Rx y.2)) := rfl
lemma wL_apply (y : X × X) : wL Ap Am y =
    (2 : ℝ)⁻¹ • (Ap (Rx y.1 + Rx y.2) - Am (Rx y.1 - Rx y.2)) := rfl

lemma n1_smul_half (w : Fv) : n1 ((2 : ℝ)⁻¹ • w) = n1 w / 2 := by
  unfold n1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  ring

variable {Ap Am} (hA : BlockOk Ap Am)

include hA in
lemma Vlin_bound (y : X × X) : ‖Vlin Ap Am y‖ ≤ 71 * ‖y‖ := by
  have h1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have h2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  have a := (n1_Rx_le y.1).trans h1
  have c := (n1_Rx_le y.2).trans h2
  have s := (hA.pn (Rx y.1 + Rx y.2)).trans (mul_le_mul_of_nonneg_left
    ((n1_add_le _ _).trans (add_le_add a c)) (by norm_num))
  have d := (hA.mn (Rx y.1 - Rx y.2)).trans (mul_le_mul_of_nonneg_left
    ((n1_sub_le _ _).trans (add_le_add a c)) (by norm_num))
  have u : n1 (uL Ap Am y) ≤ 68 * ‖y‖ := by
    rw [uL_apply, n1_smul_half]
    have := n1_add_le (Ap (Rx y.1 + Rx y.2)) (Am (Rx y.1 - Rx y.2))
    linarith
  have w : n1 (wL Ap Am y) ≤ 68 * ‖y‖ := by
    rw [wL_apply, n1_smul_half]
    have := n1_sub_le (Ap (Rx y.1 + Rx y.2)) (Am (Rx y.1 - Rx y.2))
    linarith
  have hy := norm_nonneg y
  rw [Vlin_apply]
  refine max_le ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_Ex]
    have := (norm_sub_trunc_le y.1).trans h1
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_Ex]
    have := (norm_sub_trunc_le y.2).trans h2
    linarith

noncomputable def Vop : X × X →L[ℝ] X × X := (Vlin Ap Am).mkContinuous 71 (Vlin_bound hA)

lemma Pop_Top_Pop (z : X × X) :
    Pop 276 (LJ.Top (Pop 276 z)) = (Ex (Dlin (Rx z.2)), Ex (Dlin (Rx z.1))) := by
  rw [LJ.Pop_apply, LJ.Top_apply, LJ.Pop_apply]
  exact Prod.ext (trunc_S_trunc z.2) (trunc_S_trunc z.1)

include hA in
lemma Vop_right (y : X × X) : Vop hA y - Pop 276 (LJ.Top (Pop 276 (Vop hA y))) = y := by
  have e : Vop hA y = Vlin Ap Am y := rfl
  rw [e, Pop_Top_Pop, Vlin_apply]
  have r1 : Rx (y.1 - trunc 276 y.1 + Ex (uL Ap Am y)) = uL Ap Am y := by
    rw [map_add, Rx_sub_trunc, zero_add, Rx_Ex]
  have r2 : Rx (y.2 - trunc 276 y.2 + Ex (wL Ap Am y)) = wL Ap Am y := by
    rw [map_add, Rx_sub_trunc, zero_add, Rx_Ex]
  set a := Rx y.1 with ha
  set c := Rx y.2 with hc
  have u_w : uL Ap Am y - Dlin (wL Ap Am y) = a := by
    rw [uL_apply, wL_apply, ← ha, ← hc, map_smul Dlin, map_sub Dlin, ← smul_sub]
    have h1 := hA.p1 (a + c)
    have h2 := hA.m1 (a - c)
    have e2 : Ap (a + c) + Am (a - c) - (Dlin (Ap (a + c)) - Dlin (Am (a - c))) =
        (Ap (a + c) - Dlin (Ap (a + c))) + (Am (a - c) + Dlin (Am (a - c))) := by abel
    rw [e2, h1, h2]
    funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have w_u : wL Ap Am y - Dlin (uL Ap Am y) = c := by
    rw [uL_apply, wL_apply, ← ha, ← hc, map_smul Dlin, map_add Dlin, ← smul_sub]
    have h1 := hA.p1 (a + c)
    have h2 := hA.m1 (a - c)
    have e2 : Ap (a + c) - Am (a - c) - (Dlin (Ap (a + c)) + Dlin (Am (a - c))) =
        (Ap (a + c) - Dlin (Ap (a + c))) - (Am (a - c) + Dlin (Am (a - c))) := by abel
    rw [e2, h1, h2]
    funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sub]
    dsimp only
    rw [r2]
    have : y.1 - trunc 276 y.1 + Ex (uL Ap Am y) - Ex (Dlin (wL Ap Am y)) =
        y.1 - trunc 276 y.1 + Ex (uL Ap Am y - Dlin (wL Ap Am y)) := by
      rw [map_sub]; abel
    rw [this, u_w, ha, Ex_Rx, sub_add_cancel]
  · rw [Prod.snd_sub]
    dsimp only
    rw [r1]
    have : y.2 - trunc 276 y.2 + Ex (wL Ap Am y) - Ex (Dlin (uL Ap Am y)) =
        y.2 - trunc 276 y.2 + Ex (wL Ap Am y - Dlin (uL Ap Am y)) := by
      rw [map_sub]; abel
    rw [this, w_u, hc, Ex_Rx, sub_add_cancel]

include hA in
lemma Vop_left (x : X × X) : Vop hA (x - Pop 276 (LJ.Top (Pop 276 x))) = x := by
  have e : ∀ z, Vop hA z = Vlin Ap Am z := fun _ => rfl
  rw [e, Pop_Top_Pop, Vlin_apply]
  set a := Rx x.1 with ha
  set c := Rx x.2 with hc
  set y := x - (Ex (Dlin c), Ex (Dlin a)) with hy
  have y1 : y.1 = x.1 - Ex (Dlin c) := by rw [hy]; rfl
  have y2 : y.2 = x.2 - Ex (Dlin a) := by rw [hy]; rfl
  have r1 : Rx y.1 = a - Dlin c := by rw [y1, map_sub, Rx_Ex, ← ha]
  have r2 : Rx y.2 = c - Dlin a := by rw [y2, map_sub, Rx_Ex, ← hc]
  have hs : Rx y.1 + Rx y.2 = (a + c) - Dlin (a + c) := by rw [r1, r2, map_add]; abel
  have hd : Rx y.1 - Rx y.2 = (a - c) + Dlin (a - c) := by rw [r1, r2, map_sub]; abel
  have hu : uL Ap Am y = a := by
    rw [uL_apply, hs, hd, hA.p2, hA.m2]
    funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hw : wL Ap Am y = c := by
    rw [wL_apply, hs, hd, hA.p2, hA.m2]
    funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have t1 : y.1 - trunc 276 y.1 = x.1 - trunc 276 x.1 := by
    rw [y1, map_sub, trunc_Ex]; abel
  have t2 : y.2 - trunc 276 y.2 = x.2 - trunc 276 x.2 := by
    rw [y2, map_sub, trunc_Ex]; abel
  rw [hu, hw, t1, t2, ha, hc, Ex_Rx, Ex_Rx, sub_add_cancel, sub_add_cancel]

include hA in
theorem sys_bijective_of_blockOk : Function.Bijective sys := by
  refine LJ.sys_bijective_of_finite_block 276 (Vop hA) (Vop_right hA) (Vop_left hA)
    (Λ := 71) (by norm_num) ((Vlin Ap Am).mkContinuous_norm_le (by norm_num) _) ?_
  have h1 := Sbound_le
  have h2 := tailBound_le
  have h0 := OAI.SharpPlanar.Sbound_nonneg
  have h3 := LJ.tailBound_nonneg 276
  have h4 : 1 + 71 * (1 + Sbound) ≤ 72000000 := by linarith
  refine lt_of_le_of_lt (mul_le_mul h4 h2 h3 (by norm_num)) ?_
  norm_num

end V

/-! ### The distance to the reference lists -/

lemma abs_jet_le (u0 u1 : ℝ → ℝ) (ni : Node × Bool) :
    |jet u0 u1 ni| ≤ 11 * (|u0 ni.1.val| + |u1 ni.1.val|) := by
  obtain ⟨n, i⟩ := ni
  have hq := Q_pos n.val
  have hw : nodeWeight n.val ≤ 11 :=
    (nodeWeight_le_aux n.val n.property.2).trans (by norm_num)
  have hw0 := (OAI.SharpPlanar.nodeWeight_pos n.val).le
  have hkey : |jet u0 u1 (n, i)| ≤ nodeWeight n.val * (|u0 n.val| + |u1 n.val|) := by
    unfold LJ.jet OAI.SharpPlanar.nodeWeight
    have hD := abs_nonneg (D n.val)
    have a0 := abs_nonneg (u0 n.val)
    have a1 := abs_nonneg (u1 n.val)
    have hrw : (1 + |D n.val|) / Q n.val * (|u0 n.val| + |u1 n.val|) =
        ((1 + |D n.val|) * (|u0 n.val| + |u1 n.val|)) / Q n.val := by ring
    rw [hrw]
    cases i
    · simp only [Bool.false_eq_true, if_false]
      rw [abs_div, abs_of_pos hq]
      refine div_le_div_of_nonneg_right ?_ hq.le
      nlinarith [mul_nonneg hD a0, mul_nonneg hD a1]
    · simp only [if_true]
      rw [abs_div, abs_of_pos hq]
      refine div_le_div_of_nonneg_right ?_ hq.le
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_nonneg hD a1]
  exact hkey.trans (mul_le_mul_of_nonneg_right hw (by positivity))

/-- Tail of the jet of `T - K`. -/
lemma tail_jet (u0 u1 : ℝ → ℝ) (p : CardinalData) (W : ℝ)
    (hV : 25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) ≤ W)
    (hu : ∀ s : ℝ, 277 ≤ s → |u0 s| ≤ 30000000 * Real.exp (-2 * s) ∧
      |u1 s| ≤ 30000000 * Real.exp (-2 * s)) (g : X)
    (hg : ∀ ni : Node × Bool, 276 < ni.1.val →
      g ni = jet (fun s => u0 s - K p 0 s) (fun s => u1 s - K p 1 s) ni) :
    ‖g - trunc 276 g‖ ≤ 11 * (W + 1) * (444 * (2 ^ 75 : ℝ)⁻¹) := by
  have hW : 0 ≤ W := by
    have := OAI.SharpPlanar.densityBound_nonneg
    exact le_trans (by positivity) hV
  have hbound : ∀ ni : Node × Bool, |(g - trunc 276 g) ni| ≤
      11 * (W + 1) * (if ni.1.val ≤ 276 then (0 : ℝ) else
        (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val)) := by
    intro ni
    have e : (g - trunc 276 g) ni = g ni - truncFun 276 g ni := rfl
    rw [e]
    unfold LJ.truncFun
    split_ifs with h
    · rw [sub_self, abs_zero, mul_zero]
    · have hn : 276 < ni.1.val := by omega
      have hs : (277 : ℝ) ≤ (ni.1.val : ℝ) := by exact_mod_cast hn
      have hs0 : (0 : ℝ) ≤ (ni.1.val : ℝ) := by linarith
      rw [sub_zero, hg ni hn]
      refine (abs_jet_le _ _ _).trans ?_
      have k0 := (OAI.SharpPlanar.K_bound p 0 hs0).trans
        (mul_le_mul_of_nonneg_right hV (OAI.SharpPlanar.kernelEnvelope_nonneg 0 _))
      have k1 := (OAI.SharpPlanar.K_bound p 1 hs0).trans
        (mul_le_mul_of_nonneg_right hV (OAI.SharpPlanar.kernelEnvelope_nonneg 1 _))
      obtain ⟨t0, t1⟩ := hu _ hs
      -- the targets are negligible against the kernel envelope
      have hsmall : 2 * (30000000 * Real.exp (-2 * (ni.1.val : ℝ))) ≤
          kernelEnvelope 0 ni.1.val := by
        have h1 : (1 : ℝ) / (OAI.SharpPlanar.b * OAI.SharpPlanar.h) ≥ 2 := by
          have hb : OAI.SharpPlanar.b ≤ 1 := by
            have h1 := OAI.SharpPlanar.b_sq
            have h2 := OAI.SharpPlanar.b_pos
            nlinarith
          have hh : OAI.SharpPlanar.h = 2 / 5 := rfl
          rw [hh, ge_iff_le, le_div_iff₀ (mul_pos OAI.SharpPlanar.b_pos (by norm_num))]
          linarith
        have h2 : 30000000 * Real.exp (-2 * (ni.1.val : ℝ)) ≤
            Real.exp (-OAI.SharpPlanar.kappa * (ni.1.val : ℝ)) := by
          have h3 : (30000000 : ℝ) ≤ Real.exp 277 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by
              have := Real.add_one_le_exp (1 : ℝ)
              linarith
            have h25 : (2 : ℝ) ^ 25 ≤ Real.exp 25 := by
              have e : Real.exp 25 = Real.exp 1 ^ 25 := by
                rw [← Real.exp_nat_mul]; norm_num
              rw [e]
              exact pow_le_pow_left₀ (by norm_num) h2 25
            refine le_trans (by norm_num) (h25.trans (Real.exp_le_exp.mpr (by norm_num)))
          have h4 : Real.exp 277 * Real.exp (-2 * (ni.1.val : ℝ)) ≤
              Real.exp (-OAI.SharpPlanar.kappa * (ni.1.val : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hk : OAI.SharpPlanar.kappa ≤ 1 := by
              unfold OAI.SharpPlanar.kappa
              have := Real.pi_lt_d4
              linarith
            have := mul_le_mul_of_nonneg_right hk hs0
            linarith
          exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans h4
        unfold OAI.SharpPlanar.kernelEnvelope
        rw [pow_zero, mul_one]
        exact mul_le_mul h1 h2 (by positivity) (le_trans (by norm_num) h1)
      have e1 := OAI.SharpPlanar.kernelEnvelope_nonneg 1 (ni.1.val : ℝ)
      have e0 := OAI.SharpPlanar.kernelEnvelope_nonneg 0 (ni.1.val : ℝ)
      have a0 : |u0 ni.1.val - K p 0 ni.1.val| ≤
          30000000 * Real.exp (-2 * (ni.1.val : ℝ)) + W * kernelEnvelope 0 ni.1.val :=
        (abs_sub _ _).trans (add_le_add t0 k0)
      have a1 : |u1 ni.1.val - K p 1 ni.1.val| ≤
          30000000 * Real.exp (-2 * (ni.1.val : ℝ)) + W * kernelEnvelope 1 ni.1.val :=
        (abs_sub _ _).trans (add_le_add t1 k1)
      have := mul_le_mul_of_nonneg_left (add_le_add a0 a1) (show (0 : ℝ) ≤ 11 by norm_num)
      refine this.trans ?_
      have hsum : 30000000 * Real.exp (-2 * (ni.1.val : ℝ)) + W * kernelEnvelope 0 ni.1.val +
          (30000000 * Real.exp (-2 * (ni.1.val : ℝ)) + W * kernelEnvelope 1 ni.1.val) ≤
          (W + 1) * (kernelEnvelope 0 ni.1.val + kernelEnvelope 1 ni.1.val) := by
        nlinarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hsum := LJ.summable_tail 276
  have h1 : ‖g - trunc 276 g‖ ≤ 11 * (W + 1) * tailSum 276 := by
    rw [LJ.X_norm_tsum]
    refine ((LJ.X_abs_summable _).tsum_le_tsum hbound (hsum.mul_left _)).trans (le_of_eq ?_)
    rw [tsum_mul_left]
    rfl
  exact h1.trans (mul_le_mul_of_nonneg_left tailSum_le (by positivity))

section delta

variable {q : Quad} {r : Coef × Coef} (ok : EnvOk q r)

/-- The residual at a node of the finite block. -/
lemma residual_entry (p p' : CardinalData) (t t' : ℝ → ℝ) (heq : p'.x = p'.x)
    (g : X) (hg : ∀ ni : Node × Bool,
      g ni = jet (fun s => t s - K p' 0 s) (fun s => t' s - K p' 1 s) ni - p.x ni) (n : Node) :
    g (n, false) = (t n.val - Hf p p' n.val) / Q n.val ∧
    g (n, true) = ((t' n.val - Hf' p p' n.val) - D n.val * (t n.val - Hf p p' n.val)) / Q n.val := by
  have hq := (Q_pos n.val).ne'
  obtain ⟨h0, h1⟩ := OAI.SharpPlanar.cardinal_jets p n
  rw [(OAI.SharpPlanar.cardinal_hasDerivAt p n.val).deriv] at h1
  have e0 : Hf p p' n.val = Q n.val * p.x (n, false) + K p' 0 n.val := by
    unfold LJ.Hf; rw [h0]
  have e1 : Hf' p p' n.val = Q n.val * (p.x (n, true) + D n.val * p.x (n, false)) +
      K p' 1 n.val := by
    unfold LJ.Hf'; rw [h1]
  refine ⟨?_, ?_⟩
  · rw [hg, e0]
    unfold LJ.jet
    simp only [Bool.false_eq_true, if_false]
    field_simp
    ring
  · rw [hg, e0, e1]
    unfold LJ.jet
    simp only [if_true]
    field_simp
    ring

include ok in
lemma finite_residual (hqr : ∀ k < 12, (qR k).pos = true) (side : ℕ) (g : X)
    (hg : ∀ i < 138,
      |g (node i, false)| = |Fs side (xref r.1) (xref r.2) 0 (nodeNat i) / Q (nodeNat i)| ∧
      |g (node i, true)| = |(Fs side (xref r.1) (xref r.2) 1 (nodeNat i) -
        D (nodeNat i) * Fs side (xref r.1) (xref r.2) 0 (nodeNat i)) / Q (nodeNat i)|)
    (hres : resSum (mkEnv q r) side ≤ unit / 10000000000) :
    ‖trunc 276 g‖ ≤ 1 / 10 ^ 10 := by
  have hnonneg : ∀ i, 0 ≤ resTerm (mkEnv q r) side (nodeNat i) := by
    intro i
    unfold resTerm
    split
    · decide
    · exact add_nonneg (by unfold RB.absHi; positivity) (by unfold RB.absHi; positivity)
  have hterm : ∀ i < 138, resTerm (mkEnv q r) side (nodeNat i) ≤ unit / 10000000000 := by
    intro i hi
    refine le_trans ?_ hres
    unfold resSum
    rw [sumInt_eq]
    exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_range.mpr hi)
  have hsum : n1 (Rx g) * 2 ^ 80 ≤ (resSum (mkEnv q r) side : ℝ) := by
    have e : n1 (Rx g) = ∑ i ∈ Finset.range 138, (|g (node i, false)| + |g (node i, true)|) := by
      have e1 : n1 (Rx g) = ∑ k ∈ Finset.range 276, |g (coord k)| :=
        Fin.sum_univ_eq_sum_range (fun k => |g (coord k)|) 276
      have e2 : ∀ n, ∑ k ∈ Finset.range (2 * n), |g (coord k)| =
          ∑ i ∈ Finset.range n, (|g (node i, false)| + |g (node i, true)|) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            ih]
          have a : coord (2 * n) = (node n, false) := by
            have h1 : (2 * n) / 2 = n := by omega
            have h2 : (2 * n) % 2 = 0 := by omega
            unfold coord; rw [h1, h2]; rfl
          have c : coord (2 * n + 1) = (node n, true) := by
            have h1 : (2 * n + 1) / 2 = n := by omega
            have h2 : (2 * n + 1) % 2 = 1 := by omega
            unfold coord; rw [h1, h2]; rfl
          rw [a, c]; ring
      rw [e1]
      exact e2 138
    unfold resSum
    rw [e, sumInt_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hn := nodeNat_isNode i
    have h := resTerm_sound ok (side := side) (m := nodeNat i) hn.1 hn.2
      ((nodeNat_le_iff i).mpr hi') hqr (hterm i hi')
    rw [(hg i hi').1, (hg i hi').2]
    exact h
  rw [norm_trunc_eq]
  have h1 : (resSum (mkEnv q r) side : ℝ) ≤ 2 ^ 80 / 10 ^ 10 := by
    have h2 : ((resSum (mkEnv q r) side : ℤ) : ℝ) ≤ (((unit / 10000000000 : ℤ)) : ℝ) := by
      exact_mod_cast hres
    have h3 := ediv_bounds unit 10000000000 (by norm_num)
    rw [unit_cast] at h3
    have e3 : (((10000000000 : ℤ)) : ℝ) = 10 ^ 10 := by norm_num
    rw [e3] at h3
    linarith [h3.1]
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  refine le_of_mul_le_mul_right ((hsum.trans h1).trans_eq ?_) p
  ring

include ok in
theorem close_of_checks (hqr : ∀ k < 12, (qR k).pos = true)
    (hr0 : resSum (mkEnv q r) 0 ≤ unit / 10000000000)
    (hr1 : resSum (mkEnv q r) 1 ≤ unit / 10000000000) {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am)
    {x1 x2 : X} (hsys : sys (x1, x2) = rhs) : Close r x1 x2 := by
  set xr : X × X := (xref r.1, xref r.2) with hxr
  set e : X × X := (x1, x2) - xr with he
  set r0 : X × X := rhs - sys xr with hr
  have hsysT : ∀ z : X × X, sys z = z - LJ.Top z := fun z => rfl
  have heq : e - LJ.Top e = r0 := by
    have h1 : sys e = sys (x1, x2) - sys xr := by
      rw [hsysT, hsysT, hsysT, he, map_sub]; abel
    rw [← hsysT, h1, hsys, hr]
  -- the two components of the residual
  have r01 : ∀ ni : Node × Bool, r0.1 ni =
      jet (fun s => T1 s - K (data2 (xref r.2)) 0 s)
        (fun s => T1' s - K (data2 (xref r.2)) 1 s) ni - (data1 (xref r.1)).x ni := by
    intro ni
    have h1 : r0.1 ni = rhs.1 ni - ((xref r.1) ni - (S (xref r.2)) ni) := rfl
    have h2 : rhs.1 ni = jet (fun s => T1 s - K (extras (data2 0)) 0 s)
        (fun s => T1' s - K (extras (data2 0)) 1 s) ni := rfl
    have h3 : extras (data2 0) = extras (data2 (xref r.2)) := rfl
    have h4 : (data1 (xref r.1)).x = xref r.1 := rfl
    rw [h1, h2, h3, h4, OAI.SharpPlanar.S_apply]
    have k0 : ∀ ell s, K (data2 (xref r.2)) ell s =
        K (positiveData (xref r.2)) ell s + K (extras (data2 (xref r.2))) ell s :=
      fun ell s => LJ.Q_D_split _ ell s
    unfold LJ.jet OAI.SharpPlanar.Scoords
    simp only [k0]
    have hq := (Q_pos ni.1.val).ne'
    split <;> field_simp <;> ring
  have r02 : ∀ ni : Node × Bool, r0.2 ni =
      jet (fun s => T2 s - K (data1 (xref r.1)) 0 s)
        (fun s => T2' s - K (data1 (xref r.1)) 1 s) ni - (data2 (xref r.2)).x ni := by
    intro ni
    have h1 : r0.2 ni = rhs.2 ni - ((xref r.2) ni - (S (xref r.1)) ni) := rfl
    have h2 : rhs.2 ni = jet (fun s => T2 s - K (extras (data1 0)) 0 s)
        (fun s => T2' s - K (extras (data1 0)) 1 s) ni := rfl
    have h3 : extras (data1 0) = extras (data1 (xref r.1)) := rfl
    have h4 : (data2 (xref r.2)).x = xref r.2 := rfl
    rw [h1, h2, h3, h4, OAI.SharpPlanar.S_apply]
    have k0 : ∀ ell s, K (data1 (xref r.1)) ell s =
        K (positiveData (xref r.1)) ell s + K (extras (data1 (xref r.1))) ell s :=
      fun ell s => LJ.Q_D_split _ ell s
    unfold LJ.jet OAI.SharpPlanar.Scoords
    simp only [k0]
    have hq := (Q_pos ni.1.val).ne'
    split <;> field_simp <;> ring
  -- finite part
  have hF1 : ‖trunc 276 r0.1‖ ≤ 1 / 10 ^ 10 := by
    refine finite_residual ok hqr 0 r0.1 (fun i _ => ?_) hr0
    have h := residual_entry (data1 (xref r.1)) (data2 (xref r.2)) T1 T1' rfl r0.1 r01 (node i)
    have hv : ((node i).val : ℝ) = (nodeNat i : ℝ) := rfl
    have hv' : Q (node i).val = Q (nodeNat i) := rfl
    have hv'' : D (node i).val = D (nodeNat i) := rfl
    rw [hv, hv', hv''] at h
    have hn : (0 : ℝ) < (nodeNat i : ℝ) := by exact_mod_cast (nodeNat_isNode i).1
    have f0 := Fs_zero_direct (xref r.1) (xref r.2) hn
    have f1 : Fs 0 (xref r.1) (xref r.2) 1 (nodeNat i) =
        T1' (nodeNat i) - Hf' (data1 (xref r.1)) (data2 (xref r.2)) (nodeNat i) := by
      unfold Fs; rw [if_pos rfl, T1J_one hn, HJ_one]
    rw [h.1, h.2, f0, f1]
    exact ⟨rfl, rfl⟩
  have hF2 : ‖trunc 276 r0.2‖ ≤ 1 / 10 ^ 10 := by
    refine finite_residual ok hqr 1 r0.2 (fun i _ => ?_) hr1
    have h := residual_entry (data2 (xref r.2)) (data1 (xref r.1)) T2 T2' rfl r0.2 r02 (node i)
    have hv : ((node i).val : ℝ) = (nodeNat i : ℝ) := rfl
    have hv' : Q (node i).val = Q (nodeNat i) := rfl
    have hv'' : D (node i).val = D (nodeNat i) := rfl
    rw [hv, hv', hv''] at h
    have hn : (0 : ℝ) < (nodeNat i : ℝ) := by exact_mod_cast (nodeNat_isNode i).1
    have f0 := Fs_zero_dual (xref r.1) (xref r.2) hn
    have f1 : Fs 1 (xref r.1) (xref r.2) 1 (nodeNat i) =
        Hf' (data2 (xref r.2)) (data1 (xref r.1)) (nodeNat i) - T2' (nodeNat i) := by
      unfold Fs; rw [if_neg one_ne_zero, G2J_one hn, HJ_one, sub_eq_add_neg]
    constructor
    · rw [h.1, f0, abs_div, abs_div, abs_sub_comm]
    · rw [h.2, f0, f1, abs_div, abs_div, ← abs_neg]
      congr 2; ring
  -- tail part
  have n1' := (normOk1 ok).2
  have n2' := (normOk2 ok).2
  have hW : ∀ (p : CardinalData) (co : Coef), p.x = xref co → nref co ≤ 20 →
      |p.C| ≤ 1 / 2 → |p.c₀| + |p.d₀| ≤ 10 →
      25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) ≤ 6000 := by
    intro p co hx hn hC hcd
    have h1 : ‖p.x‖ ≤ 20 := by rw [hx]; exact (norm_xref_le co).trans hn
    have h2 := mul_le_mul densityBound_le
      (show |p.c₀| + |p.d₀| + ‖p.x‖ ≤ 30 by linarith) (by positivity) (by norm_num)
    linarith
  have hC1 : |(data1 (xref r.1)).C| ≤ 1 / 2 := by
    have : (data1 (xref r.1)).C = -1 / 2 := rfl
    rw [this, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num
  have hC2 : |(data2 (xref r.2)).C| ≤ 1 / 2 := by
    have : (data2 (xref r.2)).C = 1 / 2 := rfl
    rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hW1 := hW (data1 (xref r.1)) r.1 rfl n1' hC1 (extras1 _)
  have hW2 := hW (data2 (xref r.2)) r.2 rfl n2' hC2 (extras2 _)
  have htrunc_ref : ∀ co : Coef, ∀ ni : Node × Bool, 276 < ni.1.val → xref co ni = 0 := by
    intro co ni hn
    have h := congrArg (fun z : X => z ni) (Ex_Rx (xref co))
    have h2 : xref co - trunc 276 (xref co) = 0 := by
      unfold xref
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : nodeNat k ≤ 276 := (nodeNat_le_iff k).mpr (Finset.mem_range.mp hk)
      have hv : (node k).val = nodeNat k := rfl
      rw [map_add, trunc_single, trunc_single]
      simp only [hv, if_pos hk', sub_self]
    have h3 := congrArg (fun z : X => z ni) h2
    have h4 : (xref co - trunc 276 (xref co)) ni = xref co ni - truncFun 276 (xref co) ni := rfl
    have h5 : (0 : X) ni = 0 := rfl
    simp only [h4, h5] at h3
    unfold LJ.truncFun at h3
    rw [if_neg (by omega), sub_zero] at h3
    exact h3
  have hT1 : ‖r0.1 - trunc 276 r0.1‖ ≤ 11 * (6000 + 1) * (444 * (2 ^ 75 : ℝ)⁻¹) := by
    refine tail_jet T1 T1' (data2 (xref r.2)) 6000 hW2 (fun s hs => ?_) r0.1 (fun ni hn => ?_)
    · have h1 : (1 : ℝ) ≤ s := by linarith
      have h0 : 0 < s := by linarith
      refine ⟨?_, ?_⟩
      · rw [← T1J_zero h0.ne']; exact abs_T1J_le (by norm_num) h1
      · rw [← T1J_one h0]; exact abs_T1J_le (by norm_num) h1
    · rw [r01]
      have : (data1 (xref r.1)).x ni = 0 := htrunc_ref r.1 ni hn
      rw [this, sub_zero]
  have hT2 : ‖r0.2 - trunc 276 r0.2‖ ≤ 11 * (6000 + 1) * (444 * (2 ^ 75 : ℝ)⁻¹) := by
    refine tail_jet T2 T2' (data1 (xref r.1)) 6000 hW1 (fun s hs => ?_) r0.2 (fun ni hn => ?_)
    · have h1 : (1 : ℝ) ≤ s := by linarith
      have h0 : 0 < s := by linarith
      refine ⟨?_, ?_⟩
      · have e : T2 s = -G2J 0 s := by rw [G2J_zero h0, neg_neg]
        rw [e, abs_neg]; exact abs_G2J_le (by norm_num) h1
      · have e : T2' s = -G2J 1 s := by rw [G2J_one h0, neg_neg]
        rw [e, abs_neg]; exact abs_G2J_le (by norm_num) h1
    · rw [r02]
      have : (data2 (xref r.2)).x ni = 0 := htrunc_ref r.2 ni hn
      rw [this, sub_zero]
  -- solve the block inequalities
  have hPr : ‖Pop 276 r0‖ ≤ 1 / 10 ^ 10 := by
    rw [LJ.Pop_apply]; exact max_le hF1 hF2
  have hQr : ‖r0 - Pop 276 r0‖ ≤ 11 * (6000 + 1) * (444 * (2 ^ 75 : ℝ)⁻¹) := by
    rw [LJ.Pop_apply]; exact max_le hT1 hT2
  have hPP : ∀ z : X × X, Pop 276 (Pop 276 z) = Pop 276 z := by
    intro z
    have h : ∀ y : X, trunc 276 (trunc 276 y) = trunc 276 y := fun y => by
      rw [← Ex_Rx y, trunc_Ex]
    rw [LJ.Pop_apply, LJ.Pop_apply]
    exact Prod.ext (h _) (h _)
  have hPc : ∀ z : X × X, ‖Pop 276 z‖ ≤ ‖z‖ := fun z =>
    max_le_max (norm_trunc_le z.1) (norm_trunc_le z.2)
  have hPe : Pop 276 e = Vop hA (Pop 276 r0 + Pop 276 (LJ.Top (e - Pop 276 e))) := by
    have h1 := Vop_left hA (Pop 276 e)
    rw [hPP] at h1
    have h2 : Pop 276 e - Pop 276 (LJ.Top (Pop 276 e)) =
        Pop 276 r0 + Pop 276 (LJ.Top (e - Pop 276 e)) := by
      rw [← heq, map_sub LJ.Top e (Pop 276 e), map_sub (Pop 276) e (LJ.Top e),
        map_sub (Pop 276) (LJ.Top e) (LJ.Top (Pop 276 e))]
      abel
    rw [h2] at h1
    exact h1.symm
  have hnT : ‖LJ.Top‖ ≤ Sbound := by
    refine ContinuousLinearMap.opNorm_le_bound _ OAI.SharpPlanar.Sbound_nonneg (fun z => ?_)
    refine max_le ?_ ?_
    · exact (OAI.SharpPlanar.Slinear_bound z.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le z) OAI.SharpPlanar.Sbound_nonneg)
    · exact (OAI.SharpPlanar.Slinear_bound z.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le z) OAI.SharpPlanar.Sbound_nonneg)
  have hδ : ∀ z : X × X, ‖LJ.Top z - Pop 276 (LJ.Top z)‖ ≤ tailBound 276 * ‖z‖ := by
    intro z
    refine max_le ?_ ?_
    · exact (LJ.norm_S_tail 276 z.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le z) (LJ.tailBound_nonneg 276))
    · exact (LJ.norm_S_tail 276 z.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le z) (LJ.tailBound_nonneg 276))
  have hQe : e - Pop 276 e = (r0 - Pop 276 r0) + (LJ.Top e - Pop 276 (LJ.Top e)) := by
    rw [← heq, map_sub (Pop 276) e (LJ.Top e)]; abel
  have hc : ‖e - Pop 276 e‖ ≤ 11 * (6000 + 1) * (444 * (2 ^ 75 : ℝ)⁻¹) +
      tailBound 276 * ‖e‖ := by
    rw [hQe]
    exact (norm_add_le _ _).trans (add_le_add hQr (hδ e))
  have ha : ‖Pop 276 e‖ ≤ 71 * (1 / 10 ^ 10 + Sbound * ‖e - Pop 276 e‖) := by
    refine (le_of_eq (congrArg (‖·‖) hPe)).trans ?_
    have hV : ‖Vop hA‖ ≤ 71 := (Vlin Ap Am).mkContinuous_norm_le (by norm_num) _
    refine ((Vop hA).le_of_opNorm_le hV _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (norm_add_le _ _).trans (add_le_add hPr ?_)
    exact (hPc _).trans (LJ.Top.le_of_opNorm_le hnT _)
  have hN : ‖e‖ ≤ ‖Pop 276 e‖ + ‖e - Pop 276 e‖ := by
    have := norm_add_le (Pop 276 e) (e - Pop 276 e)
    rwa [add_sub_cancel] at this
  have hsmall : ‖e‖ ≤ 1 / 10 ^ 7 := by
    have h1 := Sbound_le
    have h2 := tailBound_le
    have h0 := OAI.SharpPlanar.Sbound_nonneg
    have h3 := LJ.tailBound_nonneg 276
    have e0 := norm_nonneg e
    have c0 := norm_nonneg (e - Pop 276 e)
    have ha' : ‖Pop 276 e‖ ≤ 71 * (1 / 10 ^ 10 + 1000000 * ‖e - Pop 276 e‖) := by
      refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 c0)
    have hc' : ‖e - Pop 276 e‖ ≤ 11 * (6000 + 1) * (444 * (2 ^ 75 : ℝ)⁻¹) +
        11 * 198 * (444 * (2 ^ 75 : ℝ)⁻¹) * ‖e‖ :=
      hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 e0))
    have p75 : (2 ^ 75 : ℝ)⁻¹ = 1 / 37778931862957161709568 := by norm_num
    rw [p75] at hc'
    linarith
  unfold Close
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  exact ⟨h1.trans hsmall, h2.trans hsmall⟩

end delta

end LJCheck
