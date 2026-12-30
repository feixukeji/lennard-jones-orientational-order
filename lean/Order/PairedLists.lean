import Order.AlignedList

noncomputable section
open LJ hiding phi
open LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib
open Concrete

theorem paired_lists {b : Record} {p : Period} {y : b.Space} {l u η L R : ℝ}
    {f : Fans b p y l} (g : MovingFrame f) (I : Finset (Fin b.free))
    (c : ∀ i : ↥I, AtRoot p b y l u i.val) (d : ∀ i, DiscFrame (c i) f)
    (hl : 0 < l) (hu : 0 < u) (tw : g.twist = f.rotation g.angle)
    {U : Correction} (h : Regular η L U) (he : 0 ≤ η) (gap : η < l) (k : ℕ)
    (v : Lattice → Route b) (lengths : ∀ z ∈ offsets R, ((v z).n:ℝ) ≤ 3/5*u)
    (ends : ∀ z ∈ offsets R, (v z).position (v z).n = z)
    (weights : ∀ z ∈ offsets R, (v z).coeff = staticCoeff U l k (offsets R) z)
    (keep : ∀ z ∈ offsets R, (v z).omitPosᶜ = I ×ˢ univ ∧ (v z).omitNegᶜ = I ×ˢ univ) :
    ∑ z ∈ offsets R, g.effect (v z) =
      ∑ i : ↥I, ∑ z ∈ offsets R, ⟪staticCoeff U l k (offsets R) z,
        (c i).reference ((d i).axes g.angle 0) z-triPoint l z⟫ := by
  let term (s : Bool) (z : Lattice) (e : Spoke b) :=
    l * ⟪(v z).coeff, (g.oriented (v z) s).offset e⟫
  let total (s : Bool) (z : Lattice) := ∑ e ∈ I ×ˢ univ, term s z e
  let value (i : ↥I) := ∑ z ∈ offsets R, ⟪staticCoeff U l k (offsets R) z,
    (c i).reference ((d i).axes g.angle 0) z - triPoint l z⟫
  have split (z : Lattice) (hz : z ∈ offsets R) :
      g.effect (v z) = (total false z + total true z) / 12 := by
    simp only [MovingFrame.effect, MovingFrame.paired, (keep z hz).1, (keep z hz).2,
      total, term, MovingFrame.positive_path, MovingFrame.negative_path, inner_add_right,
      inner_sum, ← mul_sum]
    ring
  have oriented (s : Bool) :
      ∑ z ∈ offsets R, total s z = 6 * ∑ i : ↥I, value i := by
    have reindex (z : Lattice) :
        total s z = ∑ i : ↥I, ∑ a : Fin 6, term s z ((d i).initial (v z) a s) := by
      unfold total
      rw [sum_product, ← I.sum_attach]
      refine sum_congr rfl fun i _ => ?_
      let t := indexDir 0 s ((v z).spoke 0) - (d i).angle 0
      have start (a : Fin 6) : (d i).initial (v z) a s = (i.val, a + t) := by
        rw [DiscFrame.initial_eq]
        cases s <;> simp [t, indexDir, sub_eq_add_neg, add_assoc]
      simp_rw [start]
      exact (Equiv.sum_comp (Equiv.addRight t) (fun j => term s z (i.val, j))).symm
    simp_rw [reindex]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    have aligned (a : Fin 6) :
        ∑ z ∈ offsets R, term s z ((d i).initial (v z) a s) = value i :=
      aligned_list (d i) g hl hu tw a s h he gap k v lengths ends weights
    simp_rw [aligned]
    simp
  rw [sum_congr rfl split, ← sum_div, sum_add_distrib, oriented false, oriented true]
  change (6 * (∑ i : ↥I, value i) + 6 * (∑ i : ↥I, value i)) / 12 = ∑ i : ↥I, value i
  ring

end Orient.Vib
