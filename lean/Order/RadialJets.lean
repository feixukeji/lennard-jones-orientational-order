import Order.RelativeJets
import Order.WallJets
import Order.RadialJetsRoot
import Order.RadialJetsTests

noncomputable section
open LJ Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

theorem radial_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (X : Cloud) (g : Fun), polynomialArg X R d g →
      TwoCuts X R D (fun u => wallWeight (√(g u))) ∧
      ∀ lo hi, (R^d)⁻¹ ≤ lo → (R^d)⁻¹ ≤ hi-lo → hi ≤ R^d →
        TwoCuts X R D (fun u => fall lo hi (√(g u))) ∧
        TwoCuts X R D (fun u => rise lo hi (√(g u))) ∧
        TwoCuts X R D (fun u => fall lo hi |g u|) := by
  obtain ⟨D,cuts⟩ := Radial.root_cuts d
  refine ⟨D,?_⟩
  filter_upwards [cuts,eventually_ge_atTop (256:ℝ)] with R cut hr
  intro X g hg
  have base := cut X g (Radial.arg_raise (by linarith) (by omega) hg)
  refine ⟨base.1,fun lo hi hl gap hu => ?_⟩
  obtain ⟨down,up⟩ := base.2 lo hi hl gap hu
  have sq := (cut X _ (Radial.square_arg hr hg)).2 lo hi hl gap hu
  exact ⟨down,up,by simpa only [Real.sqrt_sq_eq_abs] using sq.1⟩

namespace Radial

private lemma rise_eq {R : ℝ} (hr : 0 < R) (t : ℝ) :
    rise 1 2 (R*(1-t)) = fall (1-2/R) (1-1/R) t := by
  have gap : 1-1/R-(1-2/R) = 1/R := by ring
  rw [rise,fall,gap]
  congr 1
  field_simp
  ring

private lemma scaled_cuts (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (X : Cloud) (Y : Map → Patch),
      (∀ i j, polynomialArg X R d (fun u => Y u i j)) →
      ∀ k : ℕ, (2:ℝ)^k ≤ R^d → ∀ b : ℝ, (R^d)⁻¹ ≤ b →
      ∀ v : Lattice, ∀ t ∈ tests (2^k),
        let l := fun u => √(2^k)*frob (t (fun w => Y u (v+w)))/b
        TwoCuts X R D (fun u => wallWeight (l u)) ∧
        TwoCuts X R D (fun u => rise 1 2 (R*(1-l u))) := by
  obtain ⟨D,cuts⟩ := radial_jets (6*d+1)
  refine ⟨D,?_⟩
  filter_upwards [cuts,eventually_ge_atTop (200704:ℝ)] with R cut hr
  intro X Y h k hk b hb v t ht l
  obtain ⟨g,hg,eq⟩ := test_arg hr h hk hb v ht
  have rp : 0 < R := by linarith
  have big : R ≤ R^(6*d+1) := le_self_pow₀ (by linarith) (by omega)
  have small := inv_anti₀ rp big
  have low : (R^(6*d+1))⁻¹ ≤ 1-2/R := by
    refine small.trans ?_
    field_simp
    linarith
  have gap : (R^(6*d+1))⁻¹ ≤ 1-1/R-(1-2/R) := small.trans_eq (by ring)
  have high : 1-1/R ≤ R^(6*d+1) :=
    (sub_le_self _ (by positivity)).trans ((by linarith : 1 ≤ R).trans big)
  have c := cut X g hg
  have he : (fun u => √(g u)) = l := funext eq
  refine ⟨c.1.congr (.of_forall fun u => congrArg wallWeight (congrFun he u)),?_⟩
  refine (c.2 _ _ low gap high).1.congr (.of_forall fun u => ?_)
  exact (congrArg (fall (1-2/R) (1-1/R)) (congrFun he u)).trans (rise_eq rp (l u)).symm

private lemma indexed {ι : Type} (L : List ι) (F : ι → ℝ) :
    (L.map F).prod = ∏ i : Fin L.length, F (L.get i) := by
  rw [← List.prod_ofFn]
  exact congrArg List.prod ((congrArg (List.map F) (List.ofFn_get L)).symm.trans List.map_ofFn)

end Radial

theorem contrast_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (X : Cloud) (Y : Map → Patch),
      (∀ i b, polynomialArg X R d (fun u => Y u i b)) →
      ∀ (k : ℕ), (2:ℝ)^k ≤ R^d → ∀ b : ℝ, (R^d)⁻¹ ≤ b → b ≤ R^d →
      ∀ v : Lattice,
        TwoCuts X R D (fun u =>
          ((lengths (Y u) v k).map fun t => wallWeight (√(2^k)*t/b)).prod) ∧
        TwoCuts X R D (fun u =>
          ((lengths (Y u) v k).map fun t => rise 1 2 (R*(1-√(2^k)*t/b))).prod) := by
  obtain ⟨e,each⟩ := Radial.scaled_cuts d
  obtain ⟨D,prod⟩ := both_jets e 1
  refine ⟨D,?_⟩
  filter_upwards [each,prod,eventually_ge_atTop (60:ℝ)] with R cut product hr
  intro X Y h k hk b hb _ v
  let L := tests (2^k)
  have count : ((Finset.univ : Finset (Fin L.length)).card:ℝ) ≤ R^1 := by
    rw [Finset.card_univ,Fintype.card_fin,pow_one]
    exact le_trans (by exact_mod_cast tests_card (2^k)) hr
  have item (i : Fin L.length) := cut X Y h k hk b hb v (L.get i) (List.get_mem _ _)
  simp only [lengths,List.map_map,Radial.indexed,Function.comp_apply]
  constructor
  · exact product _ X _ count (fun i _ => (item i).1)
  exact product _ X _ count (fun i _ => (item i).2)

end Orient.Swap.Jet
