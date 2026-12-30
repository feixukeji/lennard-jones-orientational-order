import Order.SelectFrame
import Order.SelectShell
import Order.StaticTaylor

noncomputable section
open LJ hiding phi
open Real Finset
open scoped Classical
namespace Orient.Vib.Root
open Concrete

theorem shell_at_mean {b : Record} {p : Period} {y : b.Space} {l B η L : ℝ}
    {U : Correction} {v : Labels b → Labels b → Lattice} {n : ℕ}
    (choice : LiftChoice p b y v (2^n)) (hr : 8*2^n ≤ p.L) (span : p.L ≤ 16*2^n)
    (reg : Regular η L U) (he : 0 < η) (hl : 0 < l) (hb : 5 ≤ B) (hB : 5 ≤ B*l)
    (fixed : b.K.Nonempty) (sep : separated p η (b.placed p y))
    (card : (b.placed p y).card = b.fixed+b.free) (k : ℕ)
    (c : ∀ i : ↥(interiorSites p b y B l k), AtRoot p b y l (discRadius B k) i.val)
    (sub : ∀ i : ↥(interiorSites p b y B l k), ∃ e : AtRoot p b y l (chartSize B k) i.val,
      ∀ w ∈ offsets (B*2^k), e.atIndex w = (c i).atIndex w)
    (A : ↥(interiorSites p b y B l k) → Plane ≃ₗᵢ[ℝ] Plane) :
    deepShell p U b y y v (listDepth B l) k =
      ∑ i, phi U (offsets (B*2^k)) k ((c i).reference (A i)) := by
  change (∑ i ∈ interiorSites p b y B l k, contribution p U b y v k (.inr i)) = _
  rw [← sum_attach (interiorSites p b y B l k)]
  refine sum_congr rfl fun i _ => ?_
  have le : k ≤ n := by
    by_contra! hk
    have depth : 32 ≤ listDepth B l := by unfold listDepth; linarith only [hB]
    have hi : i.val ∉ shallow p b y (listDepth B l * 2^k) := mem_compl.mp i.property
    rw [shallow_after span depth hk fixed] at hi
    exact hi (mem_univ _)
  obtain ⟨e, agree⟩ := sub i
  have rel : b.rel p 0 y y := by intro j m w; simp
  rw [contribution_eq choice hr reg he.le card rel (by norm_num) sep card k
    (pow_le_pow_right₀ (by norm_num) le) hl hb hB i.val e (A i), Root.identity]
  refine phi_on_list ?_ U k
  intro w hw
  simp only [DiscChart.reference, DiscChart.patch, agree w hw]

end Orient.Vib.Root
