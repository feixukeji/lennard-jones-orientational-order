import Orient.Rec.Reserve
import Orient.Rec.Bulk
import Orient.Design.Spacing

noncomputable section
open LJ LJ.Exp Filter Set
namespace Orient.Rec

variable {a : Params}

lemma address_ge (h : Reserve a) : a.geometryBound ≤ address a := by
  unfold address
  have hg : 0 ≤ a.geometryBound := zero_le_one.trans h.geom
  exact le_mul_of_one_le_right hg (le_add_of_nonneg_right
    (Real.log_nonneg ((one_le_div h.low).mpr h.high.le)))

lemma overhead_le (cold : a.Cold) (h : Reserve a) {k cells W I : ℝ}
    (hk : 1 ≤ k) (hc : 0 ≤ cells) (hw : 0 ≤ W) (hi : 0 ≤ I)
    (kf : k ≤ a.geometryBound*W)
    (tree : k+cells+W ≤ hierarchyFactor a*(W+I)) :
    k*(Real.log a.β+a.C+a.C*a.geometryBound) + a.C*(a.geometryBound*(k+cells)) +
      a.geometryBound*((1+Real.log (1/precision a))*(1+cells)+W) + a.C*(k+W) ≤
      a.c₂*a.β*(W+I) := by
  have G : 0 ≤ a.geometryBound := zero_le_one.trans h.geom
  have A := address_ge h
  have c := cold.2.1
  have ak : 0 ≤ address a := G.trans A
  have k0 : 0 ≤ k := by linarith
  have cp : 0 ≤ coefficient a := by unfold coefficient; positivity
  have t : address a * (1+cells) + a.geometryBound*W ≤ 2*address a*(k+cells+W) := by
    linarith [mul_le_mul_of_nonneg_left hk ak,mul_le_mul_of_nonneg_right A hw,
      mul_nonneg ak hc,mul_nonneg ak hw]
  have u := mul_le_mul_of_nonneg_left tree cp
  have v := mul_le_mul_of_nonneg_right h.overhead (add_nonneg hw hi)
  have l := mul_le_mul_of_nonneg_left kf h.log
  unfold coefficient at u v
  unfold address at t u v
  linarith only [l,u,v,t,mul_nonneg (mul_nonneg h.log G) hi,
    mul_nonneg c.le hc,mul_nonneg c.le hw,mul_nonneg (mul_nonneg c.le G) hw,
    mul_nonneg (mul_nonneg c.le G) hc]

lemma stage_gain (cold : a.Cold) (h : Reserve a) (j : ℕ)
    {W Wp I clean L : ℝ} (w : 0 ≤ W) (hw : W ≤ a.geometryBound*Wp) (hp : 1 ≤ Wp)
    (cost : Wp ≤ a.geometryBound*L) (hI : I ≤ W + clean) (hc : 0 ≤ clean)
    (gain : (j:ℝ)+1 ≤ 4*W + I) :
    -(a.β*a.geometryBound⁻¹/2)*L + a.logErr j + a.c₂*a.β*(W+I) - 4*a.c₂*a.β*clean ≤
      -a.c₀*a.β - a.c₂*a.β*(j+1) := by
  have g := zero_lt_one.trans_le h.geom
  have c := cold.2.2.2.1
  have b := cold.1
  have z := cold.2.2.2.2.1
  have l : 0 ≤ L := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a.geometryBound*L) g
  have reserve := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.frac b.le) l
  have u := mul_le_mul_of_nonneg_left cost (show 0 ≤ a.β*(a.c₀+12*a.c₂*a.geometryBound)
    by positivity)
  have t : a.c₀*a.β+12*a.c₂*a.β*W ≤ a.β*a.geometryBound⁻¹/2*L := by
    linarith only [reserve,u,mul_le_mul_of_nonneg_left hp (mul_nonneg z.le b.le),
      mul_le_mul_of_nonneg_left hw (mul_nonneg c.le b.le)]
  have hi := mul_le_mul_of_nonneg_left hI (mul_nonneg c.le b.le)
  have gj := mul_le_mul_of_nonneg_left gain (mul_nonneg c.le b.le)
  linarith only [t,hi,gj,cold.2.2.2.2.2.2.2.2.1 j,
    mul_nonneg (mul_nonneg c.le b.le) hc,mul_nonneg (mul_nonneg c.le b.le) w]

set_option maxHeartbeats 500000 in
lemma price (cold : a.Cold) (h : Reserve a) (j : ℕ)
    {k cells W Wp I clean L E J M F s depth len skipped : ℝ}
    (hk : 1 ≤ k) (hc : 0 ≤ cells) (hw : 0 ≤ W) (hi : 0 ≤ I)
    (kf : k ≤ a.geometryBound*W) (wp : W ≤ a.geometryBound*Wp) (hp : 1 ≤ Wp)
    (cost : Wp ≤ a.geometryBound*L) (hI : I ≤ W + clean) (hc' : 0 ≤ clean)
    (gain : (j:ℝ)+1 ≤ 4*W + I) (tree : k+cells+W ≤ hierarchyFactor a*(W+I))
    (hE : 0 ≤ E) (hJ : J ≤ M) (hL : E + (M-J) ≤ L)
    (hs : |s| ≤ a.C) (hF : -F+s ≤ a.C)
    (hd : depth ≤ a.geometryBound*(k+cells))
    (hl : len ≤ a.geometryBound*((1+Real.log (1/precision a))*(1+cells)+W+E)) :
    -a.β*a.geometryBound⁻¹*L + s*(J-M) +
      k*(Real.log a.β-F+s+|s| * a.geometryBound) + a.C*(E+depth+skipped) + a.logErr j +
      len + a.C*(k+W) - a.C*skipped + (a.β*a.geometryBound⁻¹/4)*L - 4*a.c₂*a.β*clean ≤
      -a.c₀*a.β - a.c₂*a.β*(j+1) := by
  have o := overhead_le cold h hk hc hw hi kf tree
  have g := stage_gain cold h j hw wp hp cost hI hc' gain
  have G : 0 ≤ a.geometryBound := zero_le_one.trans h.geom
  have C := cold.2.1.le
  have k0 : 0 ≤ k := by linarith
  have l : 0 ≤ L := by linarith
  have area : s*(J-M) ≤ a.C*L := by
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp hs).1 (sub_nonneg.mpr hJ),
      mul_le_mul_of_nonneg_left (show M-J ≤ L by linarith) C]
  linarith only [o,g,hl,area,mul_le_mul_of_nonneg_right h.localCost l,
    mul_le_mul_of_nonneg_left hd C,mul_le_mul_of_nonneg_left hF k0,
    mul_le_mul_of_nonneg_right hs (mul_nonneg k0 G),
    mul_le_mul_of_nonneg_left (show E ≤ L by linarith) (add_nonneg C G)]

variable {r : Run} {j : ℕ}

lemma stress_bounds (hv : r.a.Valid) (hn : Concrete.Numeric r.a)
    (fe : FreeEnergy r j) (sp : r.Spaced j) :
    |stress r j| ≤ r.a.C ∧ -r.F j (r.spacing j) + stress r j ≤ r.a.C := by
  have t := (sp.1 j le_rfl).1
  have g := (Concrete.response_at hv hn fe (le_refl j) t).1
  refine ⟨?_,?_⟩
  · have n := Concrete.hn r.a.w
    have s := Gen.spacing_pos n r.a.w.hm
    have ht := (hv.2.2.2.1.trans_le t.1).le
    have hl : 0 < r.spacing j := ell_pos n r.a.w.hm (zero_lt_one.trans_le ht)
    have le : r.spacing j ≤ Gen.spacing r.a.w.m r.a.w.n := ell_le n r.a.w.hm ht
    have e : |r.F j (r.spacing j)| + |deriv (r.F j) (r.spacing j)| ≤ r.a.Fbudget :=
      (fe.1 j le_rfl _ (mem_image_of_mem _ t)).2.1
    have u := mul_le_mul_of_nonneg_right
      (by linarith : r.spacing j ≤ 2+Gen.spacing r.a.w.m r.a.w.n)
      (abs_nonneg (deriv (r.F j) (r.spacing j)))
    have f := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (abs_nonneg _)).trans e)
      (show 0 ≤ 2+Gen.spacing r.a.w.m r.a.w.n by positivity)
    rw [Params.Fbudget,mul_div_cancel₀ _ (by positivity)] at f
    rw [stress,abs_div,abs_mul,abs_of_pos hl,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Real.sqrt_le_self_iff.mpr (Or.inr hn.big),hn.big]
  change |r.F j (r.spacing j) - stress r j| ≤ _ at g
  linarith [(abs_le.mp g).1]

end Orient.Rec
