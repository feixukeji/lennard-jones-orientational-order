import Order.BitJetsRoot

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

namespace BitJet
variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {C A : Cloud}
  {u : Map} {f : Patch}

-- All retained labels name particles in C. Injectivity on their original
-- positions makes the retained predicate equivalent before and after motion.
lemma retained_move (ready : Ready p C u) (lab : f ∈ labels a j C) (z : Plane) :
    let r := run a U
    r.retained j p (moved r j p z C f u) = Run.move p u (retained a j p (z,C,f)) := by
  intro r
  let move := fun y : Plane × Bits => (p.wrap (u y.1), y.2)
  let g := (moved r j p z C f u).2.2
  have read (i) (hi : i ∈ band a j) : g i = p.wrap (u (f i)) :=
    ite_eq_left (show i ∈ r.band j from hi)
  change (C.image move).filter (fun y => ∃ i ∈ band a j,
    rad i ≤ 5*a.R j+a.R j/4 ∧ g i = y.1) = (retained a j p (z,C,f)).image move
  rw [Finset.filter_image]
  apply congrArg (Finset.image move)
  refine Finset.filter_congr fun y hy => ?_
  constructor
  · rintro ⟨i, hi, size, eq⟩
    obtain ⟨b, hb, eb⟩ := lab.2.1 i hi
    have mem : f i ∈ C.image Prod.fst := Finset.mem_image.mpr ⟨b,hb,eb.symm⟩
    rw [read i hi] at eq
    exact ⟨i, hi, size, ready mem (Finset.mem_image_of_mem Prod.fst hy) eq⟩
  rintro ⟨i, hi, size, eq⟩
  refine ⟨i, hi, size, ?_⟩
  change f i = y.1 at eq
  rw [read i hi, eq]

lemma root_subset (a : Params) (j : ℕ) (p : Period) (z : Plane) (C A : Cloud) (f : Patch) :
    A ∪ retained a j p (z,C,f) ⊆ C ∪ A := by
  intro y hy
  rcases Finset.mem_union.mp hy with h|h
  · exact Finset.mem_union_right _ h
  exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1

private lemma move_roots (pos : 0 < a.η) (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ y ∈ A, y.1 ∈ p.domain) (ready : Ready p C u) (lab : f ∈ labels a j C)
    (z : Plane) :
    let r := run a U
    Run.move p (mobile C u) (A ∪ retained a j p (z,C,f)) =
      A ∪ r.retained j p (moved r j p z C f u) := by
  intro r
  rw [retained_move (U := U) ready lab z, Run.move, Finset.image_union]
  apply congrArg₂ (· ∪ ·)
  · refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
    intro y hy
    have out : y.1 ∉ C.image Prod.fst := by
      intro m
      obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp m
      exact distinct_sites pos sep dis hx hy eq
    exact Prod.ext (show p.wrap (mobile C u y.1) = y.1 by
      rw [mobile, ite_eq_right out, wrap_id (dom y hy)]) rfl
  refine Finset.image_congr fun y hy => ?_
  have mem := Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mp hy).1
  exact Prod.ext (congrArg p.wrap (show mobile C u y.1 = u y.1 from ite_eq_left mem)) rfl

lemma bit_product (pos : 0 < a.η) (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ y ∈ A, y.1 ∈ p.domain) (lab : f ∈ labels a j C) (z : Plane) :
    let r := run a U
    ∀ᶠ u in 𝓝 (id : Map),
      r.bits j p (Run.move p u C ∪ A) (A ∪ r.retained j p (moved r j p z C f u)) =
        ∏ y ∈ A ∪ retained a j p (z,C,f), ∏ k ∈ Finset.range (a.topBit j+1),
          r.bit p (Run.move p (mobile C u) (C ∪ A)) (p.wrap (mobile C u y.1), y.2) k := by
  intro r
  filter_upwards [mixed_near pos sep dis dom,
    (mobile_limit C).eventually (separation_near pos sep)] with u hu hm
  let I := A ∪ retained a j p (z,C,f)
  have inj : InjOn (fun y : Plane × Bits => (p.wrap (mobile C u y.1), y.2)) ↑I := by
    have sub : I ⊆ C ∪ A := root_subset a j p z C A f
    intro y hy b hb eq
    exact Prod.ext (hm.1 (Finset.mem_image_of_mem Prod.fst (sub hy))
      (Finset.mem_image_of_mem Prod.fst (sub hb)) (congrArg Prod.fst eq)) (Prod.mk.inj eq).2
  rw [← move_roots (U := U) pos sep dis dom hu.1 lab z, ← move_mobile pos sep dis dom u, Run.bits]
  exact Finset.prod_image inj

end BitJet

theorem bit_jets (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ (z : Plane) (C A : Cloud),
    separated p a.η (C ∪ A) → Disjoint C A → (∀ x ∈ C ∪ A, x.1 ∈ p.domain) →
    ∀ f ∈ labels a j C, (A ∪ retained a j p (z,C,f)).card ≤ (a.R j)^3 → ∀ X : Cloud,
      let r := run a U
      RelativeCut X (a.R j) d (fun u =>
        r.bits j p (Run.move p u C ∪ A) (A ∪ r.retained j p (moved r j p z C f u))) := by
  obtain ⟨d, root⟩ := bit_root_jets w
  obtain ⟨e, levels⟩ := prod_jets d 1
  obtain ⟨D, particles⟩ := prod_jets e 3
  refine ⟨D, ?_⟩
  filter_upwards [root, large_radius w (levels.and particles), local_scale w] with a bits products sc
  intro n v _ U j sp p hp z C A sep dis dom f lab card X r
  let I := A ∪ retained a j p (z,C,f)
  let K := Finset.range (a.topBit j+1)
  let g (y : Plane × Bits) (k : ℕ) : Fun := fun u =>
    r.bit p (Run.move p (mobile C u) (C ∪ A)) (p.wrap (mobile C u y.1), y.2) k
  have sub : I ⊆ C ∪ A := BitJet.root_subset a j p z C A f
  have count : (K.card:ℝ) ≤ (a.R j:ℝ)^1 := by
    rw [pow_one, show K.card = a.topBit j+1 from Finset.card_range _]
    have b := bit_count (sc.1.trans (radius_ge n j))
    exact Nat.cast_le.mpr (b.1.trans b.2)
  obtain ⟨level, particle⟩ := products n j
  have row (y) (hy : y ∈ I) :
      RelativeCut X (a.R j) e (fun u => ∏ k ∈ K, g y k u) := by
    refine level K X (g y) count fun k hk => ?_
    exact (bits n v U j sp p hp _ sep dom y (sub hy) k
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) C X).1
  have all := particle I X (fun y u => ∏ k ∈ K, g y k u) (by exact_mod_cast card) row
  exact all.congr ((BitJet.bit_product (U := U) v.2.2.1 sep dis
    (fun _ m => dom _ (Finset.mem_union_right _ m)) lab z).mono fun _ h => h.symm)

end Orient.Swap.Jet
