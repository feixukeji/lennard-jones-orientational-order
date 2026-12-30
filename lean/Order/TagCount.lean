import Order.TagRadius
import Order.TagChart

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l R t : ℝ} {a : Params}
  (G : Net b p y l a.analytic) {v : Copies b}

theorem tag_count (hl : 0 < l) (hq : a.analytic ≤ 1/100) (cover : TightCoverage a.analytic)
    (hr : 1 ≤ R) (buf : 64*R ≤ (a.buffer:ℝ)) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (choice : Root.LiftChoice p b y v t)
    (hp : 8*t ≤ p.L) (big : 2*R*l ≤ t) :
    (∀ x ∈ G.tags R t, G.bondOf x ∈ bonds p b y v t ∧
      vectorAt p b y v (G.bondOf x) = offset G.frame x.1 x.2) ∧
    ∀ e : Bond b, G.multiplicity R t e ≤ 6 := by
  have rp := zero_lt_one.trans_le hr
  have ht : 0 < t := lt_of_lt_of_le (by positivity) big
  have chart (x : G.Tag) (hx : x ∈ G.tags R t) :=
    G.tag_chart hl hq cover (r := max R ‖pt x.2‖) (hr.trans (le_max_left _ _)) x.1
      (G.tag_depth hl buf ok card hx)
  have mem (x : G.Tag) (hx : x ∈ G.tags R t) : x.2 ∈ offsets (max R ‖pt x.2‖) :=
    (offsets_iff _ _).mpr ⟨(G.tag_length hl big ht hx).1, le_max_right _ _⟩
  have unique (x : G.Tag) (hx : x ∈ G.tags R t) (z : Lattice) (le : ‖pt z‖ ≤ ‖pt x.2‖)
      (eq : offset G.frame x.1 x.2 = offset G.frame x.1 z) : x.2 = z := by
    have hz : z ∈ insert 0 (offsets (max R ‖pt x.2‖)) := by
      by_cases h : z = 0
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem ((offsets_iff _ _).mpr ⟨h, le.trans (le_max_right _ _)⟩)
    have same : (⟨x.2, mem_insert_of_mem (mem x hx)⟩ : ↥(insert 0 (offsets (max R ‖pt x.2‖)))) =
        ⟨z,hz⟩ := (chart x hx).1 eq
    exact congrArg Subtype.val same
  have hit (x : G.Tag) (hx : x ∈ G.tags R t) :
      G.bondOf x ∈ bonds p b y v t ∧
        vectorAt p b y v (G.bondOf x) = offset G.frame x.1 x.2 := by
    obtain ⟨nz,len⟩ := G.tag_length hl big ht hx
    have eq := G.tag_index (x := x) choice hp len ((chart x hx).2.1 _ (mem x hx))
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_, ((G.tag_iff x).mp hx).2, by rwa [eq]⟩, eq⟩
    intro loop
    apply nz
    refine unique x hx 0 (by rw [pt, triPoint_zero, norm_zero]; exact norm_nonneg _) ?_
    rw [← eq, vectorAt, loop, sub_self, choice.1, p.shift_zero, zero_add, offset_zero]
  refine ⟨hit, fun e => ?_⟩
  unfold multiplicity
  refine (card_le_card_of_injOn (t := univ) (fun x : G.Tag => x.1.2)
    (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro x hx z hz same
  obtain ⟨mx,bx⟩ := mem_filter.mp hx
  obtain ⟨mz,bz⟩ := mem_filter.mp hz
  have bond : G.bondOf x = G.bondOf z := bx.trans bz.symm
  have root : x.1 = z.1 := Prod.ext (G.label_injective (congrArg Prod.fst bond)) same
  have off := (hit x mx).2.symm.trans ((congrArg (vectorAt p b y v) bond).trans (hit z mz).2)
  refine Prod.ext root ?_
  rcases le_total ‖pt x.2‖ ‖pt z.2‖ with le | le
  · rw [root] at off
    exact (unique z mz x.2 le off.symm).symm
  rw [← root] at off
  exact unique x mx z.2 le off

end Orient.Vib.Pinned.Net
