import Orient.Vib.Gra.Displace
import Orient.Vib.Gra.Deep

/-! Exact identification of each deep physical shell with the fixed
Euclidean list of the complete lattice. It is valid simultaneously at
the mean and all compatible samples. -/
noncomputable section
open LJ hiding phi
open LJ.Local hiding phi
open Orient.Concrete Finset
open scoped Classical
namespace Orient.Vib.Root

variable {b : Record} {p : Period} {y x : b.Space} {l η L t ε : ℝ}
    {v : Labels b → Labels b → Lattice} {U : Correction}

theorem LiftChoice.rank_eq (h : LiftChoice p b y v t) (hr : 8*t ≤ p.L)
    (reg : Regular η L U) (he : 0 ≤ η)
    (card : (b.placed p y).card = b.fixed+b.free)
    (rel : b.rel p ε y x) (small : ε ≤ 1/2)
    (sep : separated p η (b.placed p x)) (cx : (b.placed p x).card = b.fixed+b.free)
    {s u : ℝ} (hs : 0 < s) (le : s ≤ t) (hl : 0 < l) (hu : 0 < u)
    (span : 2*s ≤ 2/5*u*l) (i : Labels b)
    (c : DiscChart (p.lift (points (b.placed p y))) (b.pos y i) l u)
    (Q : Plane ≃ₗᵢ[ℝ] Plane) :
    planeRank U (copyAt b p x v i) univ i s =
      insertion U (offsets (u/2)) s (c.patch (displace p b y x) Q) := by
  let z := copyAt b p y v i
  have hz (j : Labels b) : z j ∈ lifted b p y := vertex_shift b p y j (v i j)
  have e : z i = b.pos y i := by simp [z,copyAt,h.1,Period.shift,triPoint_zero]
  have root : b.pos y i ∈ lifted b p y := e ▸ hz i
  have eq : displace p b y x ∘ z = copyAt b p x v i :=
    funext fun j => displace_at card _ _ _
  rw [← eq]
  refine c.rank reg hl hu hs span (fun j _ => hz j) (mem_univ _) e
    (fun a ha d => h.hit hr (hs.trans_le le) i a ha (by linarith))
    _ Q (fun a ha => displace_lower card rel small ha root) ?_ he
  intro j _ k _ ne
  change η < ‖(displace p b y x ∘ z) j-(displace p b y x ∘ z) k‖
  rw [eq]
  exact copies_sep cx sep v i j k ne

def chartSize (B : ℝ) (k : ℕ) := 2*(B*2^k)

theorem deep_chart (atlas : Atlas b p y l) {C : ℝ} (hc : 5 ≤ C)
    {i : Fin b.free} {k : ℕ} (h : i ∉ shallow p b y ((10*C*l)*2^k)) :
    Nonempty (DiscChart (p.lift (points (b.placed p y))) (y i) l (chartSize C k)) := by
  have t := one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)
  apply atlas
  · unfold chartSize
    nlinarith
  rw [show 5*chartSize C k*l = 10*C*l*2^k by unfold chartSize; ring]
  exact h

theorem contribution_eq (h : LiftChoice p b y v t) (hr : 8*t ≤ p.L)
    (reg : Regular η L U) (he : 0 ≤ η)
    (card : (b.placed p y).card = b.fixed+b.free)
    (rel : b.rel p ε y x) (small : ε ≤ 1/2)
    (sep : separated p η (b.placed p x)) (cx : (b.placed p x).card = b.fixed+b.free)
    (k : ℕ) (le : 2^k ≤ t) (hl : 0 < l) {C : ℝ} (hc : 5 ≤ C) (hC : 5 ≤ C*l)
    (i : Fin b.free)
    (c : DiscChart (p.lift (points (b.placed p y))) (y i) l (chartSize C k))
    (Q : Plane ≃ₗᵢ[ℝ] Plane) :
    contribution p U b x v k (.inr i) =
      phi U (offsets (C*2^k)) k (c.patch (displace p b y x) Q) := by
  have ht : 0 < (2:ℝ)^k := by positivity
  have hp : 0 < C := by linarith
  have hu : 0 < chartSize C k := by unfold chartSize; positivity
  have sz : 2*2^k ≤ 2/5*chartSize C k*l := by
    unfold chartSize
    linarith [mul_le_mul_of_nonneg_right hC ht.le]
  have top := h.rank_eq hr reg he card rel small sep cx ht le hl hu sz (.inr i) c Q
  have half := h.rank_eq hr reg he card rel small sep cx (half_pos ht)
    ((half_le_self ht.le).trans le) hl hu (by linarith) (.inr i) c Q
  rw [show chartSize C k/2 = C*2^k by unfold chartSize; ring] at top half
  rw [contribution,shellValue,phi,top,half]
  rfl

end Orient.Vib.Root
