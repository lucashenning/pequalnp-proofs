import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151142 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445331179775916794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
