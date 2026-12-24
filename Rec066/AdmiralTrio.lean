module

public import Rec066.Slide
public import Rec066.AdmiralLayer

@[expose] public section

/-! The joint slide of the three inner face pyramids 13, 14, 15 of one tetrahedron of the layer keeps every face contact
tight (exact computation, `gen_trio.py`). Here: the slide `da` of pyramid 13, and the opposite slide `db`, make it overlap an
icosahedron that it meets only along an edge, for every part `s • da`, `s • db` of the slide, `0 < s ≤ 1`.
Written by `gen_trio.py`. -/

namespace Rec066.Admiral

open DictoHeptahedraProof Rec066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The face pyramid 13. -/
def P13 : List ZV := (layer.getD 13 []).headD []

/-! slide forward: face pyramid 13 against icosahedron 58 -/
def da : ZV := ((0, 0), (-13, -21), (13, 21))
def qa : ZV := ((40, 80), (-40, 0), (0, 0))
/-- The icosahedron (body 58). -/
def Ia : List ZV := (layer.getD 58 []).headD []
def Xa : ZV := ((40400, 40400), (-15920, -21040), (1120, 6240))
def XKa : ZV := ((40400, 40400), (-7600, -7600), (-7200, -7200))
def wPa : List ZP := [(90, 0), (80, 0), (200, 0), (270, 0)]
def cIa : List ZV := [((80, 40), (-40, -40), (40, 0)), ((80, 80), (0, -40), (0, 40)), ((40, 80), (-40, 0), (0, 0)), ((80, 40), (-40, -40), (-40, 0))]
def wIa : List ZP := [(149, 28), (249, -71), (192, -7), (50, 50)]
theorem chka : chkSlide P13 Ia da qa Xa XKa (640, 0) P13 wPa cIa wIa
    ((40, 40), (-40, -40), (0, 0)) ((80, 80), (0, 0), (0, 0)) (2, -1) (-1, 1) = true := by
  unfold P13 Ia; rw [layer_eq]; decide +kernel

/-! slide backward: face pyramid 13 against icosahedron 69 -/
def db : ZV := ((0, 0), (13, 21), (-13, -21))
def qb : ZV := ((80, 40), (0, 0), (0, -40))
/-- The icosahedron (body 69). -/
def Ib : List ZV := (layer.getD 69 []).headD []
def Xb : ZV := ((39200, 39200), (-80, 5040), (-16320, -21440))
def XKb : ZV := ((39200, 39200), (-8400, -8400), (-8000, -8000))
def wPb : List ZP := [(100, 0), (90, 0), (220, 0), (230, 0)]
def cIb : List ZV := [((80, 40), (0, 0), (0, -40)), ((40, 80), (0, 40), (-40, -40)), ((80, 80), (-40, 0), (-40, 0)), ((80, 40), (0, 0), (-80, -40))]
def wIb : List ZP := [(266, 32), (319, -87), (-85, 106), (140, -51)]
theorem chkb : chkSlide P13 Ib db qb Xb XKb (640, 0) P13 wPb cIb wIb
    ((40, 40), (0, 0), (-40, -40)) ((80, 80), (0, 0), (0, 0)) (-1, 1) (2, -1) = true := by
  unfold P13 Ib; rw [layer_eq]; decide +kernel

/-- The two slides are opposite. -/
theorem slides_opposite : db = zvNeg da := by decide +kernel

/-- The slide of face pyramid 13 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem trio_slide_blocked : ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da) '' interior (hull P13) ∩ interior (hull Ia)).Nonempty ∧
    ((fun x => x + s • evV db) '' interior (hull P13) ∩ interior (hull Ib)).Nonempty :=
  fun s h0 h1 => ⟨slide_overlap_of_chk chka s h0 h1, slide_overlap_of_chk chkb s h0 h1⟩

end Rec066.Admiral
