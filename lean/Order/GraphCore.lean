import Order.DefectGraph
import Order.BufferFit

/-! The depth is measured from the original pins. Enlarging the set of
stars gives more paths, but does not change the set of deep roots. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q B : ℝ} (G : Net b p y l q)

def core (B : ℝ) (k : ℕ) : Finset G.Sites :=
  (interiorSites p b y B l k).image G.ext.map ×ˢ univ

def reachSize (B : ℝ) (k : ℕ) := ⌈2*(B*2^k)⌉₊

lemma reach_mem (_hb : 0 ≤ B) {k : ℕ} {v : Lattice} (hv : v ∈ insert 0 (offsets (B*2^k))) :
    hex v ≤ reachSize B k := by
  rcases mem_insert.mp hv with rfl|m
  · exact Nat.zero_le _
  have h : (hex v:ℝ) ≤ 2*(B*2^k) := by
    linarith only [route_length v,((offsets_iff _ _).mp m).2,show 0 ≤ B*2^k by positivity]
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

lemma reach_room (hb : 5 ≤ B) (k : ℕ) :
    3*(reachSize B k:ℝ) ≤ 3/5*discRadius B k := by
  have hp : 0 < B := by linarith
  have hh : 5 ≤ B*2^k := hb.trans (le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num)))
  have up : (reachSize B k:ℝ) < 2*(B*2^k)+1 := Nat.ceil_lt_add_one (by positivity)
  unfold discRadius discLevel
  linarith only [hh,up,(Rec.Fibre.Mesh.window_size hb k).1]

lemma core_subchart (hl : 0 < l) (hb : 5 ≤ B) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) (hq : q ≤ 1/100)
    {k : ℕ} {s : G.Sites} (m : s ∈ G.core B k) :
    ∃ c : AtRoot p G.ext.layout G.ext.layout.lift l (discRadius B k) s.1,
      Nonempty (DiscFrame c G.fans) ∧
        ∃ e : AtRoot p G.ext.layout G.ext.layout.lift l (Root.chartSize B k) s.1,
          ∀ v ∈ offsets (B*2^k), e.atIndex v = c.atIndex v := by
  have subset : G.ext.layout.K ⊆ b.K := by
    intro z mz
    obtain ⟨member,bad⟩ := G.ext.bad _ mz
    rcases mem_union.mp member with h|h
    · obtain ⟨j,_,he⟩ := mem_image.mp h
      rw [fixed]
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Prod.fst he⟩
    obtain ⟨j,_,he⟩ := mem_image.mp h
    have eq : p.wrap (y j) = z := congrArg Prod.fst he
    exact (bad (eq ▸ good j)).elim
  have deep : s.1 ∈ interiorSites p G.ext.layout G.ext.layout.lift B l k := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_product.mp m).1
    rw [← eq]
    apply mem_compl.mpr
    intro near
    obtain ⟨z,hz,dist⟩ := (mem_filter.mp near).2
    rw [G.ext.positions] at dist
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,z,subset hz,dist⟩)
  have stars (i) : Good l q (lifted G.ext.layout p G.ext.layout.lift)
      (p.wrap (G.ext.layout.lift i)) := by
    rw [lifted,G.ext.same]
    exact G.ext.good i
  exact choose_frame G.fans hl hb k tc G.ext.fixed G.frame.labels
    (fun i => (G.tol i).trans hq) stars _ deep

lemma core_chart (hl : 0 < l) (hb : 5 ≤ B) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) (hq : q ≤ 1/100)
    {k : ℕ} {s : G.Sites} (m : s ∈ G.core B k) :
    ∃ c : AtRoot p G.ext.layout G.ext.layout.lift l (discRadius B k) s.1,
      Nonempty (DiscFrame c G.fans) := by
  obtain ⟨c,d,_⟩ := G.core_subchart hl hb tc fixed good hq m
  exact ⟨c,d⟩

lemma reference_zero (phys : Bool) (s : G.Sites) : G.reference phys s 0 = 0 := by
  cases phys <;> simp [reference,idealSites,offset_zero,triPoint_zero]

lemma diff_zero (phys : Bool) (u : b.Space) (s : G.Sites) : G.diff phys u s 0 = 0 := by
  rw [diff_eq,move_zero,sub_self]

lemma gradient_nn (phys : Bool) (u : b.Space) : 0 ≤ G.gradient phys u :=
  div_nonneg (orbit_nn _ _) (by norm_num)

end Orient.Vib.Pinned.Net
