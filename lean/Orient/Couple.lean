import Orient.Couple.Variance
import Orient.Couple.Stationary
import Orient.Couple.Transport

namespace Orient

theorem brascampLieb : BrascampLieb := by
  intro d K hk P hp f hf hi g hg hd pg
  exact Couple.variance_bound hk hp hf hi hg hd pg

theorem commonNoise : CommonNoise := by
  intro d e k K L hk hl P Q hp hq A B
  exact Couple.stationary A B hk hl hp hq

theorem midpointTransport : MidpointTransport := by
  intro d P Q H K hp hq A ha
  have := hp.1
  have := hq.1
  obtain ⟨J,hj,ho⟩ := Couple.optimal_plan hp.2.1 hq.2.1
  obtain ⟨hm,ht⟩ := Couple.entropy_optimal hp hq hj ho
  exact ⟨J,hj,ho,hm A ha,ht⟩

end Orient
