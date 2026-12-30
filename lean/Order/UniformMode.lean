import Order.PinnedForm

noncomputable section
open LJ LJ.Exp Real Finset
namespace Orient.Vib.Pinned

theorem uniform_mode (w : Window) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {ι : Type} [Fintype ι] {N : ℕ} {Z X : ι → Concrete.Patch}
      {s l : ℝ}, l ∈ FinVol.interval w → Consistent N Z X → 1 ≤ s → radius s ≤ N →
      let F := modeSum w.m w.n l s (orbit (grad X)) (polar X)
      c*nearest X ≤ F ∧ F ≤ C*nearest X := by
  have hr : 1 < Concrete.right w :=
    (Concrete.end_spec w (u := w.hi+1) (by linarith [w.hi_ge, w.he])).1
  let I := Set.Icc (1:ℝ) (Concrete.right w+1)
  let f := fun t => factor w.m w.n (ell w.m w.n t)
  have ne : I.Nonempty := Set.nonempty_Icc.mpr (by linarith)
  have pos (t) (ht : t ∈ I) : 0 < t := zero_lt_one.trans_le ht.1
  have lp (t) (ht : t ∈ I) := ell_pos (Concrete.hn w) w.hm (pos t ht)
  have cont : ContinuousOn f I := by
    have ce : ContinuousOn (ell w.m w.n) I :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (pos t ht).ne')
    exact (continuousOn_const.mul (ce.rpow_const fun t ht => Or.inl (lp t ht).ne')).div
      (ce.pow 2) (fun t ht => (pow_pos (lp t ht) _).ne')
  obtain ⟨x,hx,low⟩ := isCompact_Icc.exists_isMinOn ne cont
  obtain ⟨y,hy,high⟩ := isCompact_Icc.exists_isMaxOn ne cont
  have fx : 0 < f x := factor_pos w.hn w.hm (lp x hx)
  have fy : 0 < f y := factor_pos w.hn w.hm (lp y hy)
  have gap := sub_pos.mpr w.hm
  have mp : 0 < w.m+2 := by linarith [w.hn, w.hm]
  refine ⟨f x/200, 2*(f y*(w.m+2)/(w.m-w.n)), by positivity, by positivity, ?_⟩
  intro ι _ N Z X s l hl h hs size
  obtain ⟨t,ht,rfl⟩ := FinVol.interval_param (subset_closure hl)
  have g : 0 ≤ nearest X := orbit_nn X e
  obtain ⟨a,b⟩ := h.wave_bounds w size hs (lp t ht)
    ((ell_le (Concrete.hn w) w.hm ht.1).trans (spacing_le_one (Concrete.hn w) w.hm))
  refine ⟨le_trans ?_ a, b.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (low ht) (by norm_num)) g
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (high ht) mp.le) gap.le)
    (by norm_num)) g

end Orient.Vib.Pinned
