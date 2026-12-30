import Orient.Swap.Loc.DiscDistance
import Orient.Swap.Loc.MoveInside

/-! Moving each point to its filled position preserves membership of
the interior. Within the 4R contour propagate inwards along spokes. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

lemma outward (v : Lattice) : ∃ k, rad (v+eu k) = rad v+1 := by
  by_cases a : v.2.natAbs ≤ v.1.natAbs
  · rcases le_total 0 v.1 with b|b
    · exact ⟨0,by simp [rad,eu]; omega⟩
    exact ⟨3,by simp [rad,eu]; omega⟩
  rcases le_total 0 v.2 with b|b
  · exact ⟨1,by simp [rad,eu]; omega⟩
  exact ⟨4,by simp [rad,eu]; omega⟩

namespace Source
variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F Y : Patch} {v : Lattice} (h : Source a j l p ν B F)
include h

lemma fixed_boundary (hv : v ∈ Concrete.boundary (5*a.R j)) :
    F v = boundaryMap p ν v := by
  have eq := boundary_iff.mp hv
  exact h.good.2.2.2.2.2.1 _ ⟨eq.ge,by omega⟩

lemma boundary_near (v) (hv : v ∈ Concrete.boundary (5*a.R j)) :
    ‖F v-motion (a.R j) (l j) p ν v‖ ≤ 2*smallDisp (a.R j) (l j) := by
  have eq := boundary_iff.mp hv
  refine (h.close (in_patch (by omega) (by omega))).trans ?_
  unfold smallDisp
  linarith [h.tiny,h.root]

lemma band_inside (pert : Perturbed a j l p ν F Y) (lo : 4*a.R j ≤ rad v)
    (hi : rad v < 5*a.R j) : inside (5*a.R j) F (Y v) := by
  have hr := h.size.big
  have hv : v ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  obtain ⟨x,_,e,mem,_⟩ := h.good.2.2.2.2.2.2.1 v (in_extended hv)
  have before : inside (5*a.R j) F (F v) := by
    rw [← e]
    exact inside_congr (by omega) (fun w hw => (h.fixed_boundary hw).symm)
      (h.good.2.2.2.1 _ (mem.mpr hi)).2
  let Z := fillPatch (a.R j) (fitted a j l p ν) F
  have eq (u) (hu : 4*a.R j ≤ rad u) : Z u = F u := by
    unfold Z
    rw [fillPatch,taper_one h.rp hu,one_smul]
    abel
  have b (w) (hw : w ∈ Concrete.boundary (5*a.R j)) : Z w = F w :=
    eq _ (by rw [boundary_iff.mp hw]; omega)
  apply inside_perturb (by omega) h.size.pos before
  · intro w hw
    have z := boundary_iff.mp hw
    rw [← b w hw,← eq v lo]
    exact h.field_sep h.self_perturbed (by omega) (by omega) (by rintro rfl; omega)
  · intro w hw
    have z := boundary_iff.mp hw
    rw [← b w hw,← b _ (next_step (by omega) hw).1]
    obtain ⟨i,e⟩ := next_spoke w
    rw [e]
    exact (h.edge_length h.self_perturbed (by omega) i (by have := spoke_rad w i; omega)).2
  rw [norm_sub_rev,← eq v lo]
  exact (pert.2 v).trans (h.err_small.trans (by linarith [h.size.pos]))

lemma filled_inside (pert : Perturbed a j l p ν F Y) (hi : rad v < 5*a.R j) :
    inside (5*a.R j) F (Y v) := by
  have hr := h.size.big
  generalize d : 4*a.R j - rad v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases lo : 4*a.R j ≤ rad v
    · exact h.band_inside pert lo hi
    obtain ⟨i,e⟩ := outward v
    have m : 4*a.R j - rad (v+eu i) < n := by omega
    have a := ih _ m (v := v+eu i) (by omega) rfl
    have step := (h.edge_length pert (v := v) (by omega) i (by omega)).2
    refine inside_move (by omega) a fun w hw => ?_
    exact lt_of_le_of_lt (add_le_add_right (step.trans (by linarith [h.size.pos])) _)
      (deep_clear h.size.toBandSize (v := v+eu i) (by omega)
        (h.filled_near pert (by omega)) h.boundary_near w hw)

lemma interior_far (pert : Perturbed a j l p ν F Y) (hv : rad v ≤ 4*a.R j)
    {y : Plane × Bits} (hy : y ∈ ν.2.1) (u : Lattice) :
    1.4*l j ≤ ‖y.1+p.shift u-Y v‖ := by
  have hr := h.size.big
  have lp := h.size.pos
  by_contra! bad
  have le := h.long_center (by omega : rad v ≤ 6*a.R j) (h.filled_near pert (by omega))
  have e := centered (p := p) (x := y.1) (z := ν.1) u (by
    linarith [norm_sub_le_norm_sub_add_norm_sub (y.1+p.shift u) (Y v) ν.1])
  obtain ⟨dom,out⟩ := h.good.2.2.2.2.1 _ hy
  apply out
  refine ⟨dom,?_⟩
  rw [e]
  refine inside_congr (by omega) (fun _ g => h.fixed_boundary g)
    (inside_move (by omega) (h.filled_inside pert (by omega : rad v < 5*a.R j)) ?_)
  intro w hw
  rw [norm_sub_rev (Y v)]
  exact lt_trans (add_lt_add_right bad _) (deep_clear h.size.toBandSize (v := v) (by omega)
    (h.filled_near pert (by omega)) h.boundary_near w hw)

end Source
end Orient.Swap
