import Order.Wedge

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

def localCost (phys : Bool) (u : b.Space) (i : Fin b.free) :=
  ∑ v ∈ ball 20, ‖G.diff phys u (G.root i) v‖^2

theorem short_label (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (i : Fin b.free) (j : b.Label)
    (near : sepDist p (b.pos y j) (y i) < 4*l) :
    ∃ w ∈ ball 20, G.label (move G.frame w (G.root i)).1 = j := by
  by_cases same : j = Sum.inr i
  · subst j
    refine ⟨0,Rec.Fibre.in_ball.mpr (by decide),?_⟩
    rw [move_zero]
    exact G.label_map card i
  have depth : (G.root i).1 ∉ shallow p G.ext.layout G.ext.layout.lift (50*16*l) := by
    intro bad
    obtain ⟨z,hz,dist⟩ := (mem_filter.mp bad).2
    have active : (G.root i).1 ∈ G.ext.active := mem_image_of_mem G.ext.map (mem_univ i)
    have cap : 50*16 ≤ (a.buffer:ℝ) := by
      linarith only [show (1024:ℝ) ≤ a.buffer by exact_mod_cast buf]
    exact (G.ext.pin_distance ok _ active z hz).not_ge
      (dist.le.trans (mul_le_mul_of_nonneg_right cap hl.le))
  obtain ⟨_,hit,find⟩ := G.tag_chart hl hq tc (r := 16) (by norm_num) (G.root i) depth
  obtain ⟨v,hv⟩ := p.sep_approx near
  let z := b.pos y j + p.shift v
  have base : G.ext.layout.lift (G.root i).1 = y i := G.ext.positions i
  have hz : p.wrap z = p.wrap (b.pos y j) := by
    unfold z
    rw [wrap_add]
  have nz : z ≠ G.ext.layout.lift (G.root i).1 := by
    intro eq
    rw [eq, base] at hz
    exact same (labels_injective card (Prod.ext hz.symm rfl))
  have close : ‖z - G.ext.layout.lift (G.root i).1‖ ≤ 16*l/4 := by
    unfold z
    rw [base, add_sub_right_comm]
    linarith only [hv]
  obtain ⟨w,hw,hwz⟩ := find z (Root.vertex_shift b p y j v) nz close
  have arrive := hit w hw
  rw [hwz] at arrive
  have dest : G.label (move G.frame w (G.root i)).1 = j :=
    labels_injective card (Prod.ext ((G.label_pos _).symm.trans (arrive.symm.trans hz)) rfl)
  have room : w ∈ ball 20 := by
    have len : (hex w:ℝ) ≤ 20 := by
      linarith only [route_length w, ((offsets_iff _ _).mp hw).2]
    exact Rec.Fibre.in_ball.mpr (by exact_mod_cast len)
  exact ⟨w,room,dest⟩

theorem short_physical (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (u : b.Space) (i : Fin b.free) (j : b.Label)
    (near : sepDist p (b.pos y j) (y i) < 4*l) :
    ‖value b u j - u i‖^2 ≤ G.localCost true u i := by
  obtain ⟨w,room,dest⟩ := G.short_label hl hq tc buf ok card i j near
  refine le_trans ?_ (single_le_sum (f := fun t => ‖G.diff true u (G.root i) t‖^2)
    (fun _ _ => sq_nonneg _) room)
  rw [G.diff_eq]
  change _ ≤ ‖G.lift u (move G.frame w (G.root i)).1 - G.lift u (G.ext.map i)‖^2
  rw [G.at_map,G.lift_value card,dest]

theorem short_travel (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (phys : Bool) (u : b.Space) (i : Fin b.free) (j : b.Label)
    (near : sepDist p (b.pos y j) (y i) < 4*l) :
    (‖value b u j‖ - ‖u i‖)^2 ≤ G.localCost phys u i := by
  obtain ⟨w,room,dest⟩ := G.short_label hl hq tc buf ok card i j near
  refine le_trans ?_ (single_le_sum (f := fun t => ‖G.diff phys u (G.root i) t‖^2)
    (fun _ _ => sq_nonneg _) room)
  have lengths (s : G.Sites) : ‖G.components phys u s‖ = ‖G.lift u s.1‖ :=
    (G.axes phys s).norm_map _
  have start : G.lift u (G.root i).1 = u i := G.at_map u i
  have bound := abs_norm_sub_norm_le (G.components phys u (move G.frame w (G.root i)))
    (G.components phys u (G.root i))
  rw [lengths, lengths, start, G.lift_value card, dest, ← G.diff_eq] at bound
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) bound 2)

theorem local_total (phys : Bool) (u : b.Space) :
    ∑ i, G.localCost phys u i ≤ (41:ℝ)^2*800*G.gradient phys u := by
  have inj : Function.Injective G.root := fun _ _ eq => G.ext.map.injective (congrArg Prod.fst eq)
  have nn := G.gradient_nn phys u
  unfold localCost
  rw [sum_comm]
  calc
    _ ≤ ∑ _v ∈ ball 20, 800*G.gradient phys u := by
      refine sum_le_sum fun v hv => ?_
      have len : (hex v:ℝ) ≤ 20 := by exact_mod_cast Rec.Fibre.in_ball.mp hv
      have bound : 2*(hex v:ℝ)^2 ≤ 800 := by
        linarith only [pow_le_pow_left₀ (by positivity) len 2]
      refine le_trans ?_ ((G.route_energy phys u v).trans (mul_le_mul_of_nonneg_right bound nn))
      exact sum_le_sum_of_injOn G.root inj.injOn (subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      have count : ((ball 20).card:ℝ) ≤ 41^2 := by
        exact (ball_card 20).trans (by norm_num)
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count (by norm_num)) nn

end Orient.Vib.Pinned.Net
