import WordData
open LookAndSay
namespace SharpDays
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem correctWords : treeAll wordsT shape = true := by decide +kernel

noncomputable def numeric (j : Nat) : Bool :=
  treeAll wordsT (amount false j) && treeAll wordsT (amount true j)

theorem number0 : allK (List.range' 0 4) numeric = true := by decide +kernel
theorem number4 : allK (List.range' 4 4) numeric = true := by decide +kernel
theorem number8 : allK (List.range' 8 4) numeric = true := by decide +kernel
theorem number12 : allK (List.range' 12 4) numeric = true := by decide +kernel
theorem number16 : allK (List.range' 16 4) numeric = true := by decide +kernel
theorem number20 : allK (List.range' 20 4) numeric = true := by decide +kernel
theorem number24 : allK (List.range' 24 4) numeric = true := by decide +kernel
theorem number28 : allK (List.range' 28 4) numeric = true := by decide +kernel
theorem number32 : allK (List.range' 32 4) numeric = true := by decide +kernel
theorem number36 : allK (List.range' 36 4) numeric = true := by decide +kernel
theorem number40 : allK (List.range' 40 4) numeric = true := by decide +kernel
theorem number44 : allK (List.range' 44 4) numeric = true := by decide +kernel
theorem number48 : allK (List.range' 48 4) numeric = true := by decide +kernel
theorem number52 : allK (List.range' 52 4) numeric = true := by decide +kernel
theorem number56 : allK (List.range' 56 4) numeric = true := by decide +kernel
theorem number60 : allK (List.range' 60 4) numeric = true := by decide +kernel
theorem number64 : allK (List.range' 64 4) numeric = true := by decide +kernel
theorem number68 : allK (List.range' 68 4) numeric = true := by decide +kernel
theorem number72 : allK (List.range' 72 4) numeric = true := by decide +kernel
theorem number76 : allK (List.range' 76 4) numeric = true := by decide +kernel
theorem number80 : allK (List.range' 80 4) numeric = true := by decide +kernel
theorem number84 : allK (List.range' 84 4) numeric = true := by decide +kernel
theorem number88 : allK (List.range' 88 4) numeric = true := by decide +kernel

theorem numeric_all (j : Nat) (hj : j < 92) : numeric j = true := by
  by_cases h0 : j < 4
  · exact allK_true number0 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 8
  · exact allK_true number4 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 12
  · exact allK_true number8 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 16
  · exact allK_true number12 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h16 : j < 20
  · exact allK_true number16 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h20 : j < 24
  · exact allK_true number20 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h24 : j < 28
  · exact allK_true number24 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h28 : j < 32
  · exact allK_true number28 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h32 : j < 36
  · exact allK_true number32 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h36 : j < 40
  · exact allK_true number36 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h40 : j < 44
  · exact allK_true number40 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h44 : j < 48
  · exact allK_true number44 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h48 : j < 52
  · exact allK_true number48 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h52 : j < 56
  · exact allK_true number52 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h56 : j < 60
  · exact allK_true number56 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h60 : j < 64
  · exact allK_true number60 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h64 : j < 68
  · exact allK_true number64 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h68 : j < 72
  · exact allK_true number68 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h72 : j < 76
  · exact allK_true number72 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h76 : j < 80
  · exact allK_true number76 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h80 : j < 84
  · exact allK_true number80 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h84 : j < 88
  · exact allK_true number84 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h88 : j < 92
  · exact allK_true number88 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  omega
end SharpDays
