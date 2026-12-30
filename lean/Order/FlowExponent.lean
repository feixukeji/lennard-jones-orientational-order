import Order.FlowExponentInputs
import Order.FlowExponentPrice

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Thin

namespace Exponent

variable {r : Run} {j k : ℕ} {p : Period} {t : ℝ} {z : Plane} {x : Args k}
  {σ : Fin k → Bits} {I J : Finset (Fin k)} {A : Cloud} {l : List (Op k)}

private lemma ordinary (d : Bounds r j p t) (hz : z ∈ p.domain)
    (hx : x ∈ SectorSpace.domain r p k) (reg : regional r j p z x σ I J A)
    (hl : legal l) (lo : 1 ≤ l.length) (hi : l.length ≤ 7)
    (branch : l.length ≤ 6 ∨ ∃ o ∈ l, ¬ outer r j p z x o.1) (B) :
    let v := diff p σ I J A (gas r) x l B + diff p σ I J A (r.flow j t) x l B
    |v| ≤ group r j p z (positions x l) ∧ |v| ≤ price r j p z (positions x l) := by
  intro v
  by_cases far : ∀ o ∈ l, outer r j p z x o.1
  · have short : l.length ≤ 6 := branch.resolve_right (by
      rintro ⟨o,ho,h⟩
      exact h (far o ho))
    have a := far_difference d.sc hz hx reg hl hi far (d.go (l.length+1) (by omega) (by omega)) B
    have b := far_difference d.sc hz hx reg hl hi far (d.vo (l.length+1) (by omega) (by omega)) B
    exact far_prices d.sc (by simpa [positions]) ((abs_add_le _ _).trans (add_le_add a b))
  push Not at far
  obtain ⟨o,ho,near⟩ := far
  have m : x o.1 ∈ positions x l := List.mem_map.mpr ⟨o,ho,rfl⟩
  have a := basic d.sc hx reg hl (d.go l.length lo (by omega)) B
  have b := basic d.sc hx reg hl (d.vo l.length lo hi) B
  refine near_prices d.sc hz (by simpa [positions]) m (le_of_not_gt near) ?_
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

private lemma signed {a b c S G sign : ℝ} (hs : |sign| = 1) (ha : |a| ≤ G) (hb : |b| ≤ S) :
    sign * (a + (b-c)) ≤ S - sign*c + G := by
  have upper (u : ℝ) : sign*u ≤ |u| := (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])
  linarith only [(upper a).trans ha,(upper b).trans hb]

-- At order seven the old flow value is kept with its sign. The extra
-- insertion is applied exclusively to the pair energy.
private lemma highest (d : Bounds r j p t) (hz : z ∈ p.domain)
    (hx : x ∈ SectorSpace.domain r p k) (reg : regional r j p z x σ Finset.univ J A)
    (hl : legal l) (len : l.length = 7) (far : ∀ o ∈ l, outer r j p z x o.1)
    {S sign : ℝ} (hn : 0 ≤ S) (op : periodOp r p (r.flow j t) 7 S) (hs : |sign| = 1) :
    sign * (diff p σ Finset.univ J A (gas r) x l Finset.univ +
      diff p σ Finset.univ J A (r.flow j t) x l Finset.univ) ≤
      gap r j p t x σ l S sign + group r j p z (positions x l) := by
  have a := far_difference d.sc hz hx reg hl len.le far
    (d.go (l.length+1) (by omega) (by omega)) Finset.univ
  have g := (far_prices d.sc (L := positions x l) (by simp [positions,len])
    (a.trans (le_add_of_nonneg_right ((abs_nonneg _).trans a)))).1
  obtain ⟨_,_,_,dom,sep,dis⟩ := reg
  have op' : periodOp r p (r.flow j t) l.length S := by rw [len]; exact op
  have b := face_bound d.sc.eta hx sep dis dom hl hn op' Finset.univ
  have e : face p σ Finset.univ ∅ (r.flow j t) = sector p (r.flow j t) σ := by
    funext y B
    simp only [face,Finset.univ_inter,Finset.union_empty]
    rfl
  unfold diff
  rw [e]
  exact signed hs g b

end Exponent

open Exponent in
theorem flow_exponent (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → let r := run a U
    solves r j (r.flow j) → ∀ p : Period, a.radius j ≤ p.L →
    ∀ t ∈ Icc (0:ℝ) 1, working r j p t → ∀ z ∈ p.domain,
    ∀ k (x : Args k) (σ : Fin k → Bits), x ∈ SectorSpace.domain r p k →
    ∀ I J F A, regional r j p z x σ I J A →
      let u := changeLog r j p t σ I J F A
      (∃ s : Set (Args k), IsOpen s ∧ x ∈ s ∧ SmoothOn 7 s u) ∧
      ∀ l : List (Op k), legal l → 1 ≤ l.length → l.length ≤ 7 →
        (∀ o ∈ l, o.2 = none → o.1 ∈ F) →
        ((l.length ≤ 6 ∨ ∃ o ∈ l, ¬ outer r j p z x o.1) → ∀ B,
          |mixed l u x B| ≤ group r j p z (positions x l) ∧
          |mixed l u x B| ≤ price r j p z (positions x l)) ∧
        (l.length = 7 → I = Finset.univ → (∀ o ∈ l, outer r j p z x o.1) →
          ∀ S : ℝ, 0 ≤ S → periodOp r p (r.flow j t) 7 S →
          ∀ sign : ℝ, |sign| = 1 →
            sign * mixed l u x Finset.univ ≤ gap r j p t x σ l S sign +
              group r j p z (positions x l)) := by
  filter_upwards [Swap.local_scale w,gas_fee w] with a sc gf
  intro num v c U hu j _ r sol p hp t ht work z hz k x σ hx I J F A reg u
  have d : Bounds r j p t := inputs num v c sc gf hu sol hp ht work
  obtain ⟨smooth,split⟩ := prepare d.sc.eta hx reg d.gs d.vs F
  refine ⟨smooth,?_⟩
  intro l hl lo hi del
  have e (B) : mixed l u x B =
      diff p σ I J A (gas r) x l (vertex Finset.univ F B) +
      diff p σ I J A (r.flow j t) x l (vertex Finset.univ F B) := split l hi del B
  constructor
  · intro branch B
    rw [e]
    exact ordinary d hz hx reg hl lo hi branch _
  intro len all far S hn op sign hs
  rw [e,all,show vertex (Finset.univ : Finset (Fin k)) F Finset.univ = Finset.univ by
    ext; simp [vertex]]
  rw [all] at reg
  exact highest d hz hx reg hl len far hn op hs

end Orient.Evo.Flow
