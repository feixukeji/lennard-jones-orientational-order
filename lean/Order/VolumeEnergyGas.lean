import Order.VolumeEnergyImages
import Order.VolumeEnergyRead
import Order.VolumeEnergyGeometry

/-! Comparison of the scaled pair energies. The Euclidean part cancels
on every deletion face, including in a reflected coordinate system. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Energy
open Concrete Thin Flow.Exponent

variable {r : Run} {j k : ℕ} {d : Disc} {x : Args k} {σ : Fin k → Bits} {o : Op k}

private lemma flat {V : Correction} {L : ℝ} (a : admissible r j d x σ o)
    (reg : Regular r.a.η L V) (A : Finset (Fin k)) :
    mixed [o] (sector none V σ) (d.e ∘ x) A = mixed [o] (sector none V σ) x A := by
  rcases a.2.2.2 with del|eq
  · have same (B : Finset (Fin k)) : sector none V σ (d.e ∘ x) B = sector none V σ x B := by
      have sep := ((tuple a).empty B).sep
      rw [Finset.union_empty] at sep
      have e := reg.2.1 _ sep d.e
      rw [raw,Finset.image_image] at e
      exact e
    obtain ⟨i,t⟩ := o
    change t = none at del
    subst t
    simp only [mixed,same]
  rw [eq]
  rfl

private lemma scaled (r : Run) (d : Disc) (x : Args k) (σ : Fin k → Bits) (l : List (Op k)) :
    delta d (gas r) x σ l Finset.univ =
      -r.a.β * delta d (gasEnergy r.a.w) x σ l Finset.univ := by
  have h (p : Period) : sector p (gas r) σ =
      fun y A => -r.a.β * sector p (gasEnergy r.a.w) σ y A := rfl
  rw [delta,delta,h,h,MixedExp.scale,MixedExp.scale,mul_sub]

structure GasData (r : Run) (j : ℕ) (d : Disc) : Prop where
  first : control r j d (gas r) (r.B₀ j)
  pair : ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k), admissible r j d x σ o →
    ∀ i, o.1 ≠ i → |delta d (gas r) x σ [(i,none),o] Finset.univ| ≤ r.B₀ j / (1+d.R)^6

def Fees (a : Params) :=
  ∃ C D, 0 < C ∧ 0 < D ∧ C ≤ a.C ∧ 2*D ≤ a.C ∧
    Regular a.η (10+a.η) (gasEnergy a.w) ∧
    volBound a.η (10+a.η) (gasEnergy a.w) C ∧ PairTail a.w a.η D

lemma fees (w : Window) : ∀ᶠ a in table w, Fees a := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨C,hC,sm,_,vol⟩ := gas_energy w (show 0 < η from hη)
  obtain ⟨D,hD,pair⟩ := pair_tail w (show 0 < η from hη)
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 23 < 26) (max C (2*D))] with h large
  exact .of_forall fun β t _ => ⟨C,D,hC,hD,(le_max_left _ _).trans large.le,
    (le_max_right _ _).trans large.le,sm,vol,pair⟩

lemma gas_data (v : r.a.Valid) (cold : r.a.Cold) (bud : Budgets r j)
    (fee : Fees r.a) (hp : 10+r.a.η ≤ d.p.L) (hq : 10+r.a.η ≤ d.q.L) :
    GasData r j d := by
  obtain ⟨C,D,_,_,le,le',reg,vol,pair⟩ := fee
  have base : r.a.C*r.a.β ≤ r.B₀ j := by
    rw [Run.B₀]
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) ?_
    exact Finset.sum_nonneg fun i _ => by
      rw [bud.size]; exact (budget_le v.2.2.2.2.2.2.2.2.2.2.1 _).1
  have cost {b : ℝ} (h : b ≤ r.a.C) : r.a.β * b ≤ r.B₀ j := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_right h cold.1.le).trans base
  constructor
  · intro k x σ o a
    have left := vol d.p hp d.z d.R d.left k x σ o a.1 a.2.1
    have right := vol d.q hq (d.e d.z) d.S d.right k (d.e ∘ x) σ o
      (Compare.right_ball a) (Compare.right_sep a)
    rw [flat a reg,Function.comp_apply,← dist_eq_norm,d.e.dist_eq,dist_eq_norm] at right
    change |delta d (gas r) x σ [o] Finset.univ| ≤ _
    rw [scaled,abs_mul,abs_neg,abs_of_pos cold.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost le) (nn_weight d (x o.1)))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ cold.1.le
    rw [delta,weight,mul_add,mul_one_div,mul_one_div]
    exact (abs_sub_le _ (mixed [o] (sector none (gasEnergy r.a.w) σ) x Finset.univ) _).trans
      (add_le_add left ((abs_sub_comm _ _).le.trans right))
  intro k x σ o a i ne
  have left := pair d.p hp d.z d.R d.nonneg d.left k x σ o i ne a.1 a.2.1
  have right := pair d.q hq (d.e d.z) d.R d.nonneg (right_length d) k (d.e ∘ x) σ o i ne
    (fun i => iso_ball _ (a.1 i)) (Compare.right_sep a)
  have same : mixed [(i,none),o] (sector none (gasEnergy r.a.w) σ) (d.e ∘ x) Finset.univ =
      mixed [(i,none),o] (sector none (gasEnergy r.a.w) σ) x Finset.univ :=
    congrArg₂ (· - ·) (flat a reg _) (flat a reg _)
  rw [same] at right
  have rad := d.nonneg
  rw [scaled,abs_mul,abs_neg,abs_of_pos cold.1]
  refine le_trans ?_ (div_le_div_of_nonneg_right (cost le') (by positivity))
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cold.1.le
  rw [delta,two_mul,add_div]
  exact (abs_sub_le _ (mixed [(i,none),o] (sector none (gasEnergy r.a.w) σ) x Finset.univ) _).trans
    (add_le_add left ((abs_sub_comm _ _).le.trans right))

end Orient.Evo.Volume.Energy
