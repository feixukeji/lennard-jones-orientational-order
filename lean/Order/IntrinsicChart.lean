import Order.WallChart

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma chart_of_room (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (pin : b.K.Nonempty)
    {s : G.Sites} {N : ℕ} {r : ℝ} (hr : 1 ≤ r) (size : (N:ℝ) ≤ r)
    (deep : ∀ z ∈ b.K, 50*r*l ≤ sepDist p (G.ext.layout.lift s.1) z) :
    G.chartAt s N := by
  have depth : s.1 ∉ shallow p G.ext.layout G.ext.layout.lift (50*r*l) := by
    intro near
    obtain ⟨z,hz,dist⟩ := (mem_filter.mp near).2
    exact dist.not_ge (deep z (G.fixed_subset fixed hz))
  constructor
  · have cover : DiscCoverage q := by
      intro S z t u ht hu hz stars
      obtain ⟨c,_⟩ := tc S z t u ht hu hz stars
      exact ⟨c⟩
    have good (j) : Good l q (lifted G.ext.layout p G.ext.layout.lift)
        (p.wrap (G.ext.layout.lift j)) := by
      rw [lifted, G.ext.same]
      exact G.ext.good j
    have hu : 10 ≤ 10*r := by linarith only [hr]
    rw [show 50*r*l = 5*(10*r)*l by ring] at depth
    obtain ⟨c⟩ := free_atlas cover hl G.ext.fixed good s.1 (10*r) hu depth
    obtain ⟨d⟩ := disc_frame hl hu c G.ext.fixed depth G.fans G.frame.labels
      (fun j => (G.tol j).trans hq)
    refine disc_flat (N := N) d G.frame ?_ s.2
    linarith only [size,hr]
  obtain ⟨inj,hit,_⟩ := G.tag_chart hl hq tc hr s depth
  have fits (v) (hv : v ∈ ball N) : ‖pt v‖ ≤ r :=
    (Rec.Fibre.Mesh.point_hex v).trans ((Nat.cast_le.mpr (Rec.Fibre.in_ball.mp hv)).trans size)
  have mem (v) (hv : v ∈ ball N) : v ∈ insert 0 (offsets r) := by
    by_cases h : v = 0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem ((offsets_iff _ _).mpr ⟨h, fits v hv⟩)
  have wrap (v) (hv : v ∈ ball N) :
      p.wrap (G.ext.layout.lift s.1 + offset G.frame s v) =
        p.wrap (G.ext.layout.lift (move G.frame v s).1) := by
    rcases mem_insert.mp (mem v hv) with rfl | h
    · rw [offset_zero, add_zero, move_zero]
    exact hit v h
  have len (v) (hv : v ∈ ball N) : ‖offset G.frame s v‖ ≤ 2*r*l := by
    refine (G.offset_length hl s v).trans ?_
    gcongr
    exact fits v hv
  obtain ⟨z,hz⟩ := pin
  have bound : 50*r*l ≤ 2*p.L := (deep z hz).trans (Rec.diameter p _ _)
  have unique {x y : Plane} (eq : p.wrap x = p.wrap y) (close : ‖x-y‖ < p.L) : x = y := by
    obtain ⟨a,ha⟩ := (p.wrap_spec x).2
    obtain ⟨b,hb⟩ := (p.wrap_spec y).2
    rw [ha, hb, eq, add_sub_add_left_eq_sub] at close
    have same : a = b := by
      by_contra ne
      exact (Root.period_gap ne).not_gt close
    rw [ha, hb, eq, same]
  intro v hv w hw eq
  change (move G.frame v s).1 = (move G.frame w s).1 at eq
  have off : offset G.frame s v = offset G.frame s w := by
    apply add_left_cancel (a := G.ext.layout.lift s.1)
    apply unique
    · rw [wrap v hv, wrap w hw, eq]
    rw [add_sub_add_left_eq_sub]
    refine (norm_sub_le _ _).trans_lt ((add_le_add (len v hv) (len w hw)).trans_lt ?_)
    linarith only [bound, p.pos]
  have same : (⟨v,mem v hv⟩ : ↥(insert 0 (offsets r))) = ⟨w,mem w hw⟩ := inj off
  exact congrArg Subtype.val same

lemma chart_of_depth (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (pin : b.K.Nonempty)
    {i : Fin b.free} {m : ℕ} (hm : 1 ≤ m)
    (deep : ∀ z ∈ b.K, 1024*m*l ≤ sepDist p (y i) z) :
    G.chartAt (G.root i) (8*m) := by
  apply G.chart_of_room hl hq tc fixed pin (r := 8*(m:ℝ))
    (by linarith only [show (1:ℝ) ≤ m by exact_mod_cast hm]) (by push_cast; exact le_rfl)
  intro z hz
  change _ ≤ sepDist p (G.ext.layout.lift (G.ext.map i)) z
  rw [G.ext.positions]
  refine le_trans ?_ (deep z hz)
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl.le]

end Orient.Vib.Pinned.Net
