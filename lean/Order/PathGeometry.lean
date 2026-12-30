import Order.PathFields
import Order.PathSmall
import Order.StripCurvature

noncomputable section
open LJ LJ.Local Real Filter
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem seam_paths (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
      ∀ n, n+1 ≤ last a j → 0 < width (a.R j) (n+1) → ∀ p ν (both : Bool),
      let r := run a U
      let l := r.spacing j
      let R := a.R j
      Vib.Margin a l ∧ 4*a.η < l ∧
      (∀ x ∈ r.seams j p ν, ringClose a l (Ring R) (restrict (Ring R) x.field)) ∧
      (∀ x ∈ r.seams j p ν, ∀ y ∈ r.seams j p ν,
        nearPath a l R x.field y.field (stripSign R (n+1) both)) := by
  obtain ⟨d, hd, _, gap⟩ := window_gap w
  obtain ⟨B, hb, lip⟩ := profile_lipschitz
  have eta : ∀ᶠ a in table w, a.η < d/2 := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with η he
    intro _ _ _ _ _ _
    exact .of_forall fun _ => .of_forall fun _ _ _ => he
  filter_upwards [Vib.FinVol.domains w, gap, eta, path_small w hb hd]
    with a dom lower tiny scales
  intro num _ U j sp n hn hw p ν both r l R
  have mem : l ∈ Vib.FinVol.interval a.w := dom.extend ⟨r.tRef j, (sp.1 j le_rfl).1, rfl⟩
  have m := dom.margin l mem
  have hl : d ≤ l := by linarith only [lower l mem, hd]
  have lp := hd.trans_le hl
  obtain ⟨tau, large, small⟩ := scales num j (n+1) hn hw l hl
  have inside {i : Lattice} (hi : i ∈ Ring R) (x : Seam) :
      i ∈ supplied R x.oldCore x.periodic :=
    in_supplied (annulus_mem.mp hi).1 (annulus_mem.mp hi).2
  have amp (x) (hx : x ∈ r.seams j p ν) (i) (hi : i ∈ Ring R) :
      ‖x.field i‖ ≤ size a j := hx.1.2.2.2.2.2.1 i (inside hi x)
  have edge (x) (hx : x ∈ r.seams j p ν) (i) (hi : i ∈ Ring R) (k) (hk : k ∈ Ring R)
      (e : hex (k-i) = 1) : ‖x.field k-x.field i‖ ≤ a.pairTol * √a.β * l / 100 := by
    have step : ‖x.field i-x.field k‖ ≤ √a.β * min (a.η/4) (l*a.τ/1000) :=
      hx.1.2.2.2.2.2.2 i (inside hi x) k (inside hk x) 0 (by rwa [smul_zero, add_zero])
    rw [norm_sub_rev]
    refine step.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (sqrt_nonneg _)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left tau (mul_nonneg (sqrt_nonneg a.β) lp.le),
      mul_nonneg m.tol.le (mul_nonneg (sqrt_nonneg a.β) lp.le)]
  have bp := zero_lt_one.trans_le hb
  have slow (i k : Ring R) (e : hex (k.val-i.val) = 1) :
      |stripSign R (n+1) both k - stripSign R (n+1) both i| ≤ B/(width R (n+1):ℝ) := by
    obtain ⟨u, hu⟩ := Rigid.hex_one.mp e
    have adj := coord_adjacent (both := both) (e := (i.val,u)) hw
    simp only [tip, ← hu, add_sub_cancel] at adj
    refine (lip _ (coord_unit (both := both) hw k) _ (coord_unit (both := both) hw i)).2.1.trans ?_
    exact (mul_le_mul_of_nonneg_left adj bp.le).trans_eq (by rw [← mul_div_assoc, mul_one])
  refine ⟨m, by linarith only [lower l mem, tiny], ?_, ?_⟩
  · intro x hx
    refine ring_close m large _ (fun i => amp x hx _ i.property) ?_
    intro i k e
    refine (edge x hx _ i.property _ k.property e).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg m.tol.le (sqrt_nonneg _)) lp.le)
      (by norm_num) (by norm_num)
  intro x hx y hy
  have nn : 0 ≤ size a j := by
    have cp := zero_lt_one.trans_le num.big
    unfold size
    positivity
  refine near_paths m (by positivity) nn large small (amp x hx) (amp y hy)
    (edge x hx) (edge y hy) ?_ slow
  intro i
  unfold stripSign sigma
  rw [abs_mul, abs_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (theta_le _)).trans (theta_le _)

end Orient.Swap.Str
