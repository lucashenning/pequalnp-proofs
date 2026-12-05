import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160655 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932724938965232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
