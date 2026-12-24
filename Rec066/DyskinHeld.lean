module

public import Rec066.DyskinPieces1

@[expose] public section

/-! The contact data of the tested pieces are right, every face of a tested piece is on the surface of the layer
or carries a contact, and no locked piece can make a small rigid motion. Written by `gen_layer.py`. -/

namespace Rec066.Dyskin

open DictoHeptahedraProof Rec066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The contact corners of every tested piece are the corners of the polygons in which its parts meet the parts of
other bodies. -/
theorem dyskin_contacts : ∀ p ∈ tested, ContactData layer p.1 p.2 := by
  rw [layer_eq]
  intro p hp
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · exact (contactData_of_chk p021_chk).1
  · exact (contactData_of_chk p022_chk).1
  · exact (contactData_of_chk p023_chk).1
  · exact (contactData_of_chk p029_chk).1
  · exact (contactData_of_chk p030_chk).1
  · exact (contactData_of_chk p031_chk).1
  · exact (contactData_of_chk p032_chk).1
  · exact (contactData_of_chk p033_chk).1
  · exact (contactData_of_chk p038_chk).1
  · exact (contactData_of_chk p039_chk).1
  · exact (contactData_of_chk p040_chk).1
  · exact (contactData_of_chk p041_chk).1
  · exact (contactData_of_chk p042_chk).1
  · exact (contactData_of_chk p047_chk).1
  · exact (contactData_of_chk p048_chk).1
  · exact (contactData_of_chk p049_chk).1
  · exact (contactData_of_chk p050_chk).1
  · exact (contactData_of_chk p051_chk).1
  · exact (contactData_of_chk p057_chk).1
  · exact (contactData_of_chk p058_chk).1
  · exact (contactData_of_chk p059_chk).1

/-- Every face of every tested piece is on the surface of the layer, or inside its own body, or carries a contact. -/
theorem dyskin_interior : ∀ p ∈ tested, Surrounded layer u p.1 p.2 := by
  rw [layer_eq]
  intro p hp
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · exact surrounded_of_chk p021_sur
  · exact surrounded_of_chk p022_sur
  · exact surrounded_of_chk p023_sur
  · exact surrounded_of_chk p029_sur
  · exact surrounded_of_chk p030_sur
  · exact surrounded_of_chk p031_sur
  · exact surrounded_of_chk p032_sur
  · exact surrounded_of_chk p033_sur
  · exact surrounded_of_chk p038_sur
  · exact surrounded_of_chk p039_sur
  · exact surrounded_of_chk p040_sur
  · exact surrounded_of_chk p041_sur
  · exact surrounded_of_chk p042_sur
  · exact surrounded_of_chk p047_sur
  · exact surrounded_of_chk p048_sur
  · exact surrounded_of_chk p049_sur
  · exact surrounded_of_chk p050_sur
  · exact surrounded_of_chk p051_sur
  · exact surrounded_of_chk p057_sur
  · exact surrounded_of_chk p058_sur
  · exact surrounded_of_chk p059_sur

/-- No locked piece can make a small rigid motion, the other bodies fixed. -/
theorem dyskin_held : ∀ i ∈ [21, 22, 23, 29, 30, 31, 32, 33, 38, 39, 40, 41, 42, 47, 48, 49, 50, 51, 57, 58, 59],
    HeldIn layer i := by
  rw [layer_eq]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · exact heldIn_of_chk p021_chk (by decide) p021_locked
  · exact heldIn_of_chk p022_chk (by decide) p022_locked
  · exact heldIn_of_chk p023_chk (by decide) p023_locked
  · exact heldIn_of_chk p029_chk (by decide) p029_locked
  · exact heldIn_of_chk p030_chk (by decide) p030_locked
  · exact heldIn_of_chk p031_chk (by decide) p031_locked
  · exact heldIn_of_chk p032_chk (by decide) p032_locked
  · exact heldIn_of_chk p033_chk (by decide) p033_locked
  · exact heldIn_of_chk p038_chk (by decide) p038_locked
  · exact heldIn_of_chk p039_chk (by decide) p039_locked
  · exact heldIn_of_chk p040_chk (by decide) p040_locked
  · exact heldIn_of_chk p041_chk (by decide) p041_locked
  · exact heldIn_of_chk p042_chk (by decide) p042_locked
  · exact heldIn_of_chk p047_chk (by decide) p047_locked
  · exact heldIn_of_chk p048_chk (by decide) p048_locked
  · exact heldIn_of_chk p049_chk (by decide) p049_locked
  · exact heldIn_of_chk p050_chk (by decide) p050_locked
  · exact heldIn_of_chk p051_chk (by decide) p051_locked
  · exact heldIn_of_chk p057_chk (by decide) p057_locked
  · exact heldIn_of_chk p058_chk (by decide) p058_locked
  · exact heldIn_of_chk p059_chk (by decide) p059_locked

end Rec066.Dyskin
