import LJ.Num.Delta

/-! A sharper bound for the inverse of the interpolation operator. -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData K S Scoords Q D Q_pos densityBound kernelEnvelope
  positiveData nodeWeight)
open LJ (sys trunc truncFun Pop jet)

lemma jet_pair (u0 u1 : ℝ → ℝ) (n : Node) :
    |jet u0 u1 (n, false)| + |jet u0 u1 (n, true)| ≤
      179 / 100 * (|u0 n.val| + |u1 n.val|) := by
  have hq := Q_pos n.val
  have hw := nodeWeight_le_aux n.val n.property.2
  have hkey : |jet u0 u1 (n, false)| + |jet u0 u1 (n, true)| ≤
      nodeWeight n.val * (|u0 n.val| + |u1 n.val|) := by
    unfold LJ.jet OAI.SharpPlanar.nodeWeight
    have hD := abs_nonneg (D n.val)
    have a0 := abs_nonneg (u0 n.val)
    have a1 := abs_nonneg (u1 n.val)
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [abs_div, abs_div, abs_of_pos hq, ← add_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hq.le
    have h := abs_sub (u1 n.val) (D n.val * u0 n.val)
    rw [abs_mul] at h
    nlinarith [mul_nonneg hD a1]
  exact hkey.trans (mul_le_mul_of_nonneg_right hw (by positivity))

lemma node_sum_tail :
    Summable (fun n : Node => if n.val ≤ 276 then (0 : ℝ) else Real.exp (-(1877 / 10000) * n.val)) ∧
    (∑' n : Node, if n.val ≤ 276 then (0 : ℝ) else Real.exp (-(1877 / 10000) * n.val)) ≤
      6 * (2 ^ 75 : ℝ)⁻¹ := by
  set f : ℕ → ℝ := fun n => if n ≤ 276 then (0 : ℝ) else Real.exp (-(1877 / 10000) * n) with hf
  have f0 : ∀ n, 0 ≤ f n := by
    intro n; rw [hf]; dsimp only; split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le f0 (fun n => ?_) geom_bound.2
    rw [hf]; dsimp only; split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hinj : Function.Injective (fun n : Node => n.val) := fun _ _ h => Subtype.ext h
  have hsN : Summable (fun n : Node => f n.val) := hs.comp_injective hinj
  refine ⟨hsN, ?_⟩
  have h1 : (∑' n : Node, f n.val) ≤ ∑' n, f n :=
    Summable.tsum_le_tsum_of_inj (fun n : Node => n.val) hinj (fun _ _ => f0 _) (fun _ => le_rfl)
      hsN hs
  refine h1.trans ?_
  rw [← hs.sum_add_tsum_nat_add 277]
  have h2 : ∑ i ∈ Finset.range 277, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [hf]; dsimp only; rw [if_pos (by omega)]
  have e : ∀ n : ℕ, f (n + 277) =
      Real.exp (-(1877 / 10000) * 277) * Real.exp (-(1877 / 10000) * n) := by
    intro n
    rw [hf]; dsimp only
    rw [if_neg (by omega), ← Real.exp_add]; congr 1; push_cast; ring
  rw [h2, zero_add, tsum_congr e, tsum_mul_left, mul_comm]
  exact mul_le_mul geom_bound.1 exp_tail_277 (Real.exp_pos _).le (by norm_num)

lemma node_sum_all :
    Summable (fun n : Node => Real.exp (-(1877 / 10000) * n.val)) ∧
    (∑' n : Node, Real.exp (-(1877 / 10000) * (n.val : ℝ))) ≤ 6 := by
  obtain ⟨h6, hs⟩ := geom_bound
  set f : ℕ → ℝ := fun n => Real.exp (-(1877 / 10000) * n) with hf
  have hinj : Function.Injective (fun n : Node => n.val) := fun _ _ h => Subtype.ext h
  have hsN : Summable (fun n : Node => f n.val) := hs.comp_injective hinj
  have f0 : ∀ n, 0 ≤ f n := fun n => (Real.exp_pos _).le
  have h1 : (∑' n : Node, f n.val) ≤ ∑' n, f n :=
    Summable.tsum_le_tsum_of_inj (fun n : Node => n.val) hinj (fun _ _ => f0 _) (fun _ => le_rfl)
      hsN hs
  exact ⟨hsN, h1.trans h6⟩

/-- The norm of a list of jets with exponential decay. -/
lemma jet_norm_le {g : X} {u0 u1 : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hg : ∀ ni, g ni = jet u0 u1 ni)
    (hu : ∀ n : Node, |u0 n.val| + |u1 n.val| ≤
      W * (37 * Real.exp (-(1877 / 10000) * (n.val : ℝ)))) :
    ‖g‖ ≤ 179 / 100 * W * 37 * 6 := by
  rw [OAI.SharpPlanar.X_norm]
  have h : ∀ n : Node, |g (n, false)| + |g (n, true)| ≤
      179 / 100 * W * 37 * Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by
    intro n
    rw [hg, hg]
    refine (jet_pair u0 u1 n).trans ?_
    have := mul_le_mul_of_nonneg_left (hu n) (by norm_num : (0 : ℝ) ≤ 179 / 100)
    linarith
  refine ((OAI.SharpPlanar.X_summable_pairs g).tsum_le_tsum h
    (node_sum_all.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left node_sum_all.2 (by positivity)

lemma jet_tail_le {g : X} {u0 u1 : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hg : ∀ ni : Node × Bool, 276 < ni.1.val → g ni = jet u0 u1 ni)
    (hu : ∀ n : Node, 276 < n.val → |u0 n.val| + |u1 n.val| ≤
      W * (37 * Real.exp (-(1877 / 10000) * (n.val : ℝ)))) :
    ‖g - trunc 276 g‖ ≤ 179 / 100 * W * 37 * (6 * (2 ^ 75 : ℝ)⁻¹) := by
  rw [OAI.SharpPlanar.X_norm]
  have h : ∀ n : Node, |(g - trunc 276 g) (n, false)| + |(g - trunc 276 g) (n, true)| ≤
      179 / 100 * W * 37 *
        (if n.val ≤ 276 then (0 : ℝ) else Real.exp (-(1877 / 10000) * (n.val : ℝ))) := by
    intro n
    have e : ∀ i, (g - trunc 276 g) (n, i) = g (n, i) - truncFun 276 g (n, i) := fun _ => rfl
    rw [e, e]
    unfold LJ.truncFun
    dsimp only
    by_cases hn : n.val ≤ 276
    · rw [if_pos hn, if_pos hn, if_pos hn]; simp
    · rw [if_neg hn, if_neg hn, if_neg hn, sub_zero, sub_zero, hg _ (by simpa using hn),
        hg _ (by simpa using hn)]
      refine (jet_pair u0 u1 n).trans ?_
      have := mul_le_mul_of_nonneg_left (hu n (by omega)) (by norm_num : (0 : ℝ) ≤ 179 / 100)
      linarith
  refine ((OAI.SharpPlanar.X_summable_pairs (g - trunc 276 g)).tsum_le_tsum h
    (node_sum_tail.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left node_sum_tail.2 (by positivity)

/-- The kernel part at a node. -/
lemma K_node_le {p : CardinalData} {W : ℝ}
    (hV : 25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) ≤ W) (n : ℕ) :
    |K p 0 n| + |K p 1 n| ≤ W * (37 * Real.exp (-(1877 / 10000) * (n : ℝ))) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hW : 0 ≤ W := by
    have := OAI.SharpPlanar.densityBound_nonneg
    exact le_trans (by positivity) hV
  have k0 := (OAI.SharpPlanar.K_bound p 0 hn).trans
    (mul_le_mul_of_nonneg_right hV (OAI.SharpPlanar.kernelEnvelope_nonneg 0 _))
  have k1 := (OAI.SharpPlanar.K_bound p 1 hn).trans
    (mul_le_mul_of_nonneg_right hV (OAI.SharpPlanar.kernelEnvelope_nonneg 1 _))
  have h := mul_le_mul_of_nonneg_left (env_le n) hW
  linarith

lemma S_eq_jet (y : X) (ni : Node × Bool) :
    S y ni = jet (fun s => -K (positiveData y) 0 s) (fun s => -K (positiveData y) 1 s) ni := by
  rw [OAI.SharpPlanar.S_apply]
  unfold OAI.SharpPlanar.Scoords LJ.jet
  dsimp only
  split
  · congr 1; ring
  · rfl

lemma positive_W (y : X) :
    25 * |(positiveData y).C| + densityBound * (|(positiveData y).c₀| + |(positiveData y).d₀| +
      ‖(positiveData y).x‖) ≤ 198 * ‖y‖ := by
  have e : 25 * |(positiveData y).C| + densityBound * (|(positiveData y).c₀| +
      |(positiveData y).d₀| + ‖(positiveData y).x‖) = densityBound * ‖y‖ := by
    simp [positiveData]
  rw [e]
  exact mul_le_mul_of_nonneg_right densityBound_le (norm_nonneg _)

lemma S_norm_le (y : X) : ‖S y‖ ≤ 78682 * ‖y‖ := by
  have h := jet_norm_le (g := S y) (W := 198 * ‖y‖) (by positivity) (S_eq_jet y) (fun n => by
    rw [abs_neg, abs_neg]; exact K_node_le (positive_W y) n.val)
  have := norm_nonneg y
  linarith

lemma S_tail_le (y : X) : ‖S y - trunc 276 (S y)‖ ≤ 78682 * (2 ^ 75 : ℝ)⁻¹ * ‖y‖ := by
  have h := jet_tail_le (g := S y) (W := 198 * ‖y‖) (by positivity) (fun ni _ => S_eq_jet y ni)
    (fun n _ => by rw [abs_neg, abs_neg]; exact K_node_le (positive_W y) n.val)
  have h1 : 0 ≤ (2 ^ 75 : ℝ)⁻¹ * ‖y‖ := by positivity
  nlinarith

/-- The inverse of the interpolation operator. -/
theorem sys_inv_bound {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am) (e : X × X) :
    ‖e‖ ≤ 71001 / 1000 * ‖Pop 276 (sys e)‖ + 5600000 * ‖sys e - Pop 276 (sys e)‖ := by
  set r0 : X × X := sys e with hr
  have heq : e - LJ.Top e = r0 := rfl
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
  have hnT : ∀ z : X × X, ‖LJ.Top z‖ ≤ 78682 * ‖z‖ := by
    intro z
    refine max_le ?_ ?_
    · exact (S_norm_le z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (by norm_num))
    · exact (S_norm_le z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by norm_num))
  have hδ : ∀ z : X × X, ‖LJ.Top z - Pop 276 (LJ.Top z)‖ ≤ 78682 * (2 ^ 75 : ℝ)⁻¹ * ‖z‖ := by
    intro z
    refine max_le ?_ ?_
    · exact (S_tail_le z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))
    · exact (S_tail_le z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity))
  have hQe : e - Pop 276 e = (r0 - Pop 276 r0) + (LJ.Top e - Pop 276 (LJ.Top e)) := by
    rw [← heq, map_sub (Pop 276) e (LJ.Top e)]; abel
  have hc : ‖e - Pop 276 e‖ ≤ ‖r0 - Pop 276 r0‖ + 78682 * (2 ^ 75 : ℝ)⁻¹ * ‖e‖ := by
    refine (le_of_eq (congrArg (‖·‖) hQe)).trans ?_
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hδ e))
  have ha : ‖Pop 276 e‖ ≤ 71 * (‖Pop 276 r0‖ + 78682 * ‖e - Pop 276 e‖) := by
    refine (le_of_eq (congrArg (‖·‖) hPe)).trans ?_
    have hV : ‖Vop hA‖ ≤ 71 := (Vlin Ap Am).mkContinuous_norm_le (by norm_num) _
    refine ((Vop hA).le_of_opNorm_le hV _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (hPc _).trans (hnT _)
  have hN : ‖e‖ ≤ ‖Pop 276 e‖ + ‖e - Pop 276 e‖ := by
    have := norm_add_le (Pop 276 e) (e - Pop 276 e)
    rwa [add_sub_cancel] at this
  have p75 : (2 ^ 75 : ℝ)⁻¹ = 1 / 37778931862957161709568 := by norm_num
  rw [p75] at hc
  have e0 := norm_nonneg e
  have p0 := norm_nonneg (Pop 276 r0)
  have q0 := norm_nonneg (r0 - Pop 276 r0)
  linarith

end LJCheck
