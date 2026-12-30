import Orient.Evo.Low.Scale

noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M] {a : Params} {l η L : ℝ} {u : Field M} {U : Correction}

lemma sum_remainder (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (tiny : 1620*a.b ≤ a.pairTol*l)
    (reg : Regular η L U) (he : η < l) (k : ℕ) :
    ∑ i, remainder a U l k (delta u i) =
      ∑ i, (Concrete.phi U (offsets (listRadius a * 2^k)) k (triPoint l) -
        Concrete.phi U (offsets (listRadius a * 2^k)) k (rel a l u i)) := by
  simp only [remainder,shield_one h b β hl tiny,zero_smul,add_zero,one_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,phi_cancel reg hl he,
    mul_zero,rel]

def penalty (a : Params) (U : Correction) (l : ℝ) {M : ℕ} (u : Field M) :=
  ∑ i, ∑ k ∈ (Finset.range (Nat.log 2 M+1)).filter (fun k => 8*listRadius a*2^k ≤ M),
    remainder a U l k (delta u i)

omit [NeZero M] in
lemma smooth_split (a : Params) (U : Correction) (l : ℝ) (u : Field M) :
    smoothEnergy a U l u = pairPart a l u + penalty a U l u := by
  rw [smoothEnergy,Finset.sum_add_distrib]
  rfl

lemma penalty_eq (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (tiny : 1620*a.b ≤ a.pairTol*l)
    (reg : Regular η L U) (he : η < l) (sm : 1620*a.b ≤ l/2)
    (s : Scale (listRadius a) M (cut (listRadius a) M)) (cover : 2 ≤ listRadius a*l) :
    let R := listRadius a
    let K := cut R M
    penalty a U l u = ∑ i, (value R U (triPoint l) K - value R U (rel a l u i) K) := by
  intro R K
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one s.one
  have t (v) : ‖Rigid.T v‖ ≤ R * ‖triPoint l v‖ := by
    rw [norm_scaled hl.le,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by unfold R; linarith)
  have d (i) (v) : ‖Rigid.T v‖ ≤ R * ‖rel a l u i v‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (rel_lower h b β hl sm i v) rp.le)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by unfold R; linarith)
  rw [penalty,cut_list s,Finset.sum_comm,
    Finset.sum_congr rfl (fun k _ => sum_remainder h b β hl tiny reg he k),Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (collapse (tri_zero l) rp t U K) (collapse (rel_zero _ _ _ _) rp (d i) U K)

lemma clean_small {r : Run} {j : ℕ} {b : ℝ}
    (h : small η L b (r.U j)) : small η L b (r.zeroBit j) := by
  have e (p) (n : ℕ) (σ : Fin n → Bits) :
      sector p (r.zeroBit j) σ = sector p (r.U j) (fun _ => ∅ : Fin n → Bits) := by
    funext x S
    rw [sector,sector,Run.zeroBit,Finset.image_image]
    rfl
  refine ⟨⟨fun p => by simp [Run.zeroBit,h.1.1],?_,?_⟩,?_,?_⟩
  · intro X sep f
    let Y := X.image fun z => (z.1,(∅:Bits))
    have d : separated none η Y := by
      intro x hx y hy ne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
      exact sep a ha c hc (fun t => ne (by rw [t]))
    refine Eq.trans ?_ (h.1.2.1 _ d f)
    simp only [Run.zeroBit,Y,Finset.image_image]
    rfl
  · intro p hp n x σ sep
    rw [e]
    exact h.1.2.2 _ hp n x _ sep
  · intro p hp z R l n x σ o m sep
    rw [e,e]
    exact h.2.1 p hp z R l n x _ o m sep
  intro k hk le p hp n x σ o m
  rw [e]
  exact h.2.2 k hk le p hp n x _ o m

end Orient.Evo.Low
