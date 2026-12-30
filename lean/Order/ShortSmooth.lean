import Order.DefectGraph

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R δ : ℝ} {a : Params}
  (G : Net b p y l q)

theorem short_smooth (hl : 0 < l) (m : Margin a (l/2)) (small : δ ≤ l/2)
    (fit : ∀ s : G.Sites, closeSite (radius R) p G.ext.layout.lift l G.ext.active s.1 →
      ∃ θ, Fitted G.frame (radius R) δ s θ)
    (phys : Bool) : ContDiff ℝ 2 (G.short phys a R) := by
  unfold short
  apply ContDiff.div_const
  apply ContDiff.div_const
  apply ContDiff.sum
  intro v hv
  obtain ⟨ne, dist⟩ := (offsets_iff v R).mp hv
  have seen : hex v ≤ radius R := covered_hex le_rfl dist
  apply ContDiff.sum
  intro s _
  by_cases near : closeSite (radius R) p G.ext.layout.lift l G.ext.active s.1
  · have len : l/2 ≤ ‖edge (G.reference phys) v s‖ := by
      have base := Mod.tri_le ne l
      cases phys
      · simp only [edge, reference, Bool.false_eq_true, ↓reduceIte, idealSites, triPoint_zero,
          sub_zero]
        linarith only [hl, base]
      · obtain ⟨θ, aligned⟩ := fit s near
        have err := aligned v seen
        rw [norm_sub_rev] at err
        have low := (norm_sub_norm_le _ _).trans err
        rw [LinearIsometryEquiv.norm_map] at low
        simp only [edge, reference, ↓reduceIte, offset_zero, sub_zero]
        linarith only [base, low, small]
    exact ((pair_smooth m len).comp (G.diff_smooth phys s v)).of_le (by norm_num)
  have miss : s.1 ∉ G.ext.active ∧ (move G.frame v s).1 ∉ G.ext.active := by
    apply not_or.mp
    intro touch
    apply near
    refine (both_close G.frame hl G.ext.active s (v := 0) (Nat.zero_le _) seen ?_).1
    rw [move_zero]
    exact touch.imp id Or.inl
  have zero (w : b.Space) : G.diff phys w s v = 0 := by
    rw [G.diff_eq, G.active phys w _ miss.2, G.active phys w _ miss.1, sub_zero]
  simp_rw [zero]
  exact contDiff_const

lemma short_second (phys : Bool) (sm : ContDiff ℝ 2 (G.short phys a R)) (u v : b.Space) :
    Mod.D₂ (G.short phys a R) u v v =
      deriv (deriv (pairLine a (G.reference phys) (G.samples phys v) (G.samples phys u) R)) 0 / 6 := by
  have divide (F : ℝ → ℝ) : deriv (fun t => F t / 6) = fun t => deriv F t / 6 :=
    funext fun _ => deriv_div_const _
  rw [← (Mod.Line.along (sm.contDiffAt (x := u)) v).second.deriv, G.short_line,
    divide, deriv_div_const]

end Orient.Vib.Pinned.Net
