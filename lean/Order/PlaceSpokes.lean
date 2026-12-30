import Order.SpokeChart

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R T : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M : ℕ} {D : Finset Lattice}

lemma open_root (hl : 0 < l) (pin : b.K.Nonempty) (size : narrow D M)
    (deep : 150*M ≤ G.distance s) {x : Lattice} (hx : x ∈ D)
    (h : Fin 6) (z : Plane) (hz : z ∈ b.K) :
    149*M*l ≤ sepDist p (G.ext.layout.lift (G.oriented s (x,h)).1) z := by
  have len : 2*(hex x:ℝ) ≤ M := by exact_mod_cast size x hx
  have room : 149*M ≤ G.distance (move G.frame x s) := by
    linarith only [deep, len, (abs_le.mp (G.distance_gap hl pin s x)).1]
  have bound : G.distance (move G.frame x s) ≤
      sepDist p (G.ext.layout.lift (move G.frame x s).1) z / l :=
    div_le_div_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) (⟨z,hz⟩ : ↥b.K)) hl.le
  exact (le_div_iff₀ hl).mp (room.trans bound)

lemma open_pair (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (size : narrow D M)
    (deep : 150*M ≤ G.distance s) {x : Lattice} (hx : x ∈ D)
    (h : Fin 6) {v : Lattice} (hv : ‖pt v‖ ≤ M) :
    G.oriented s (x,h) ∈ G.pairRoots R v := by
  refine mem_filter.mpr ⟨mem_univ _, Or.inr ?_⟩
  intro near
  obtain ⟨z,hz,close⟩ := (mem_filter.mp near).2
  have sep := G.open_root hl pin size deep hx h z (G.fixed_subset fixed hz)
  have le : 50*‖pt v‖ ≤ 149*M := by linarith only [hv, Nat.cast_nonneg (α := ℝ) M]
  exact close.not_ge ((mul_le_mul_of_nonneg_right le hl.le).trans sep)

lemma open_list (hl : 0 < l) (pin : b.K.Nonempty)
    (openP : G.openAt s M) (size : narrow D M)
    (deep : 150*M ≤ G.distance s) {x : Lattice} (hx : x ∈ D)
    (h : Fin 6) {k : ℕ} (hv : 8*T*2^k ≤ M) :
    G.oriented s (x,h) ∈ G.core T k := by
  obtain ⟨i,_,eq⟩ := mem_image.mp (openP.2 x (size.sub hx))
  refine mem_product.mpr ⟨mem_image.mpr ⟨i,?_,eq⟩, mem_univ _⟩
  apply mem_compl.mpr
  intro near
  obtain ⟨z,hz,close⟩ := (mem_filter.mp near).2
  have sep := G.open_root hl pin size deep hx h z hz
  change 149*M*l ≤ sepDist p (G.ext.layout.lift (move G.frame x s).1) z at sep
  rw [← eq, G.ext.positions] at sep
  apply close.not_ge
  refine le_trans ?_ sep
  unfold listDepth
  linarith only [mul_le_mul_of_nonneg_right hv hl.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hl.le]

end Orient.Vib.Pinned.Net
