module

public import Rec066.Slide
public import Rec066.AdmiralLayer

@[expose] public section

/-! The joint slide of the three inner face pyramids of a tetrahedron of the layer keeps every face contact tight (exact
computation, `gen_trio.py`). Here, for one pyramid of each of the six trios: the slide `da…` and the opposite slide `db…` make
the pyramid overlap an icosahedron that it meets only along an edge, for every part `s • da…`, `s • db…` of the slide,
`0 < s ≤ 1`. Written by `gen_trio.py`. -/

namespace Rec066.Admiral

open DictoHeptahedraProof Rec066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! trio (13, 14, 15): face pyramid 13 -/
/-- The face pyramid 13. -/
def P013 : List ZV := (layer.getD 13 []).headD []
/-- The slide of pyramid 13, forward, and the icosahedron (body 58) that it enters. -/
def da013 : ZV := ((0, 0), (-13, -21), (13, 21))
def Ia013 : List ZV := (layer.getD 58 []).headD []
theorem chka013 : chkSlide P013 Ia013 da013 ((40, 80), (-40, 0), (0, 0)) ((40400, 40400), (-15920, -21040), (1120, 6240))
    ((40400, 40400), (-7600, -7600), (-7200, -7200)) (640, 0) P013 [(90, 0), (80, 0), (200, 0), (270, 0)]
    [((80, 40), (-40, -40), (40, 0)), ((80, 80), (0, -40), (0, 40)), ((40, 80), (-40, 0), (0, 0)), ((80, 40), (-40, -40), (-40, 0))]
    [(149, 28), (249, -71), (192, -7), (50, 50)]
    ((40, 40), (-40, -40), (0, 0)) ((80, 80), (0, 0), (0, 0)) (2, -1) (-1, 1) = true := by
  unfold P013 Ia013; rw [layer_eq]; decide +kernel
/-- The slide of pyramid 13, backward, and the icosahedron (body 69) that it enters. -/
def db013 : ZV := ((0, 0), (13, 21), (-13, -21))
def Ib013 : List ZV := (layer.getD 69 []).headD []
theorem chkb013 : chkSlide P013 Ib013 db013 ((80, 40), (0, 0), (0, -40)) ((39200, 39200), (-80, 5040), (-16320, -21440))
    ((39200, 39200), (-8400, -8400), (-8000, -8000)) (640, 0) P013 [(100, 0), (90, 0), (220, 0), (230, 0)]
    [((80, 40), (0, 0), (0, -40)), ((40, 80), (0, 40), (-40, -40)), ((80, 80), (-40, 0), (-40, 0)), ((80, 40), (0, 0), (-80, -40))]
    [(266, 32), (319, -87), (-85, 106), (140, -51)]
    ((40, 40), (0, 0), (-40, -40)) ((80, 80), (0, 0), (0, 0)) (-1, 1) (2, -1) = true := by
  unfold P013 Ib013; rw [layer_eq]; decide +kernel

/-- The slide of face pyramid 13 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem slide_blocked_p013 : db013 = zvNeg da013 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da013) '' interior (hull P013) ∩ interior (hull Ia013)).Nonempty ∧
    ((fun x => x + s • evV db013) '' interior (hull P013) ∩ interior (hull Ib013)).Nonempty :=
  ⟨by decide +kernel, fun s h0 h1 => ⟨slide_overlap_of_chk chka013 s h0 h1, slide_overlap_of_chk chkb013 s h0 h1⟩⟩

/-! trio (24, 25, 26): face pyramid 24 -/
/-- The face pyramid 24. -/
def P024 : List ZV := (layer.getD 24 []).headD []
/-- The slide of pyramid 24, forward, and the icosahedron (body 35) that it enters. -/
def da024 : ZV := ((-13, -21), (13, 21), (0, 0))
def Ia024 : List ZV := (layer.getD 35 []).headD []
theorem chka024 : chkSlide P024 Ia024 da024 ((40, 40), (0, 40), (-40, 0)) ((25280, 20160), (16720, 21840), (-13600, -13600))
    ((33600, 33600), (8400, 8400), (-13600, -13600)) (640, 0) P024 [(100, 0), (230, 0), (220, 0), (90, 0)]
    [((40, 0), (40, 40), (0, -40)), ((40, 40), (80, 40), (-40, 0)), ((40, 40), (0, 40), (-40, 0)), ((80, 40), (40, 0), (-40, -40))]
    [(324, -82), (145, -51), (261, 27), (-90, 106)]
    ((40, 40), (40, 40), (0, 0)) ((40, 40), (0, 0), (-40, -40)) (-1, 1) (2, -1) = true := by
  unfold P024 Ia024; rw [layer_eq]; decide +kernel
/-- The slide of pyramid 24, backward, and the icosahedron (body 69) that it enters. -/
def db024 : ZV := ((13, 21), (-13, -21), (0, 0))
def Ib024 : List ZV := (layer.getD 69 []).headD []
theorem chkb024 : chkSlide P024 Ib024 db024 ((80, 40), (0, 0), (0, -40)) ((41120, 46240), (-720, -5840), (-14800, -14800))
    ((32800, 32800), (7600, 7600), (-14800, -14800)) (640, 0) P024 [(90, 0), (270, 0), (200, 0), (80, 0)]
    [((80, 40), (0, 0), (0, -40)), ((80, 80), (40, 0), (-40, 0)), ((80, 80), (-40, 0), (-40, 0)), ((40, 80), (0, -40), (-40, -40))]
    [(197, 3), (50, 50), (144, 23), (249, -76)]
    ((40, 40), (0, 0), (-40, -40)) ((80, 80), (0, 0), (0, 0)) (-1, 1) (2, -1) = true := by
  unfold P024 Ib024; rw [layer_eq]; decide +kernel

/-- The slide of face pyramid 24 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem slide_blocked_p024 : db024 = zvNeg da024 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da024) '' interior (hull P024) ∩ interior (hull Ia024)).Nonempty ∧
    ((fun x => x + s • evV db024) '' interior (hull P024) ∩ interior (hull Ib024)).Nonempty :=
  ⟨by decide +kernel, fun s h0 h1 => ⟨slide_overlap_of_chk chka024 s h0 h1, slide_overlap_of_chk chkb024 s h0 h1⟩⟩

/-! trio (43, 44, 45): face pyramid 43 -/
/-- The face pyramid 43. -/
def P043 : List ZV := (layer.getD 43 []).headD []
/-- The slide of pyramid 43, forward, and the icosahedron (body 88) that it enters. -/
def da043 : ZV := ((0, 0), (-13, -21), (13, 21))
def Ia043 : List ZV := (layer.getD 88 []).headD []
theorem chka043 : chkSlide P043 Ia043 da043 ((80, 120), (-80, -40), (0, 0)) ((66000, 66000), (-41520, -46640), (1120, 6240))
    ((66000, 66000), (-33200, -33200), (-7200, -7200)) (640, 0) P043 [(90, 0), (80, 0), (200, 0), (270, 0)]
    [((120, 80), (-80, -80), (40, 0)), ((120, 120), (-40, -80), (0, 40)), ((80, 120), (-80, -40), (0, 0)), ((120, 80), (-80, -80), (-40, 0))]
    [(149, 28), (249, -71), (192, -7), (50, 50)]
    ((80, 80), (-80, -80), (0, 0)) ((120, 120), (-40, -40), (0, 0)) (2, -1) (-1, 1) = true := by
  unfold P043 Ia043; rw [layer_eq]; decide +kernel
/-- The slide of pyramid 43, backward, and the icosahedron (body 99) that it enters. -/
def db043 : ZV := ((0, 0), (13, 21), (-13, -21))
def Ib043 : List ZV := (layer.getD 99 []).headD []
theorem chkb043 : chkSlide P043 Ib043 db043 ((120, 80), (-40, -40), (0, -40)) ((64800, 64800), (-25680, -20560), (-16320, -21440))
    ((64800, 64800), (-34000, -34000), (-8000, -8000)) (640, 0) P043 [(100, 0), (90, 0), (220, 0), (230, 0)]
    [((120, 80), (-40, -40), (0, -40)), ((80, 120), (-40, 0), (-40, -40)), ((120, 120), (-80, -40), (-40, 0)), ((120, 80), (-40, -40), (-80, -40))]
    [(266, 32), (319, -87), (-85, 106), (140, -51)]
    ((80, 80), (-40, -40), (-40, -40)) ((120, 120), (-40, -40), (0, 0)) (-1, 1) (2, -1) = true := by
  unfold P043 Ib043; rw [layer_eq]; decide +kernel

/-- The slide of face pyramid 43 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem slide_blocked_p043 : db043 = zvNeg da043 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da043) '' interior (hull P043) ∩ interior (hull Ia043)).Nonempty ∧
    ((fun x => x + s • evV db043) '' interior (hull P043) ∩ interior (hull Ib043)).Nonempty :=
  ⟨by decide +kernel, fun s h0 h1 => ⟨slide_overlap_of_chk chka043 s h0 h1, slide_overlap_of_chk chkb043 s h0 h1⟩⟩

/-! trio (51, 52, 53): face pyramid 51 -/
/-- The face pyramid 51. -/
def P051 : List ZV := (layer.getD 51 []).headD []
/-- The slide of pyramid 51, forward, and the icosahedron (body 99) that it enters. -/
def da051 : ZV := ((0, 0), (-13, -21), (13, 21))
def Ia051 : List ZV := (layer.getD 99 []).headD []
theorem chka051 : chkSlide P051 Ia051 da051 ((80, 120), (-40, 0), (-40, -40)) ((66000, 66000), (-15920, -21040), (-24480, -19360))
    ((66000, 66000), (-7600, -7600), (-32800, -32800)) (640, 0) P051 [(90, 0), (80, 0), (200, 0), (270, 0)]
    [((120, 80), (-40, -40), (0, -40)), ((120, 120), (0, -40), (-40, 0)), ((80, 120), (-40, 0), (-40, -40)), ((120, 80), (-40, -40), (-80, -40))]
    [(149, 28), (249, -71), (192, -7), (50, 50)]
    ((80, 80), (-40, -40), (-40, -40)) ((120, 120), (0, 0), (-40, -40)) (2, -1) (-1, 1) = true := by
  unfold P051 Ia051; rw [layer_eq]; decide +kernel
/-- The slide of pyramid 51, backward, and the icosahedron (body 110) that it enters. -/
def db051 : ZV := ((0, 0), (13, 21), (-13, -21))
def Ib051 : List ZV := (layer.getD 110 []).headD []
theorem chkb051 : chkSlide P051 Ib051 db051 ((120, 80), (0, 0), (-40, -80)) ((64800, 64800), (-80, 5040), (-41920, -47040))
    ((64800, 64800), (-8400, -8400), (-33600, -33600)) (640, 0) P051 [(100, 0), (90, 0), (220, 0), (230, 0)]
    [((120, 80), (0, 0), (-40, -80)), ((80, 120), (0, 40), (-80, -80)), ((120, 120), (-40, 0), (-80, -40)), ((120, 80), (0, 0), (-120, -80))]
    [(266, 32), (319, -87), (-85, 106), (140, -51)]
    ((80, 80), (0, 0), (-80, -80)) ((120, 120), (0, 0), (-40, -40)) (-1, 1) (2, -1) = true := by
  unfold P051 Ib051; rw [layer_eq]; decide +kernel

/-- The slide of face pyramid 51 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem slide_blocked_p051 : db051 = zvNeg da051 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da051) '' interior (hull P051) ∩ interior (hull Ia051)).Nonempty ∧
    ((fun x => x + s • evV db051) '' interior (hull P051) ∩ interior (hull Ib051)).Nonempty :=
  ⟨by decide +kernel, fun s h0 h1 => ⟨slide_overlap_of_chk chka051 s h0 h1, slide_overlap_of_chk chkb051 s h0 h1⟩⟩

/-! trio (54, 55, 56): face pyramid 54 -/
/-- The face pyramid 54. -/
def P054 : List ZV := (layer.getD 54 []).headD []
/-- The slide of pyramid 54, forward, and the icosahedron (body 69) that it enters. -/
def da054 : ZV := ((-13, -21), (13, 21), (0, 0))
def Ia054 : List ZV := (layer.getD 69 []).headD []
theorem chka054 : chkSlide P054 Ia054 da054 ((80, 80), (-40, 0), (-40, 0)) ((50880, 45760), (-8880, -3760), (-13600, -13600))
    ((59200, 59200), (-17200, -17200), (-13600, -13600)) (640, 0) P054 [(100, 0), (230, 0), (220, 0), (90, 0)]
    [((80, 40), (0, 0), (0, -40)), ((80, 80), (40, 0), (-40, 0)), ((80, 80), (-40, 0), (-40, 0)), ((120, 80), (0, -40), (-40, -40))]
    [(324, -82), (145, -51), (261, 27), (-90, 106)]
    ((80, 80), (0, 0), (0, 0)) ((80, 80), (-40, -40), (-40, -40)) (-1, 1) (2, -1) = true := by
  unfold P054 Ia054; rw [layer_eq]; decide +kernel
/-- The slide of pyramid 54, backward, and the icosahedron (body 99) that it enters. -/
def db054 : ZV := ((13, 21), (-13, -21), (0, 0))
def Ib054 : List ZV := (layer.getD 99 []).headD []
theorem chkb054 : chkSlide P054 Ib054 db054 ((120, 80), (-40, -40), (0, -40)) ((66720, 71840), (-26320, -31440), (-14800, -14800))
    ((58400, 58400), (-18000, -18000), (-14800, -14800)) (640, 0) P054 [(90, 0), (270, 0), (200, 0), (80, 0)]
    [((120, 80), (-40, -40), (0, -40)), ((120, 120), (0, -40), (-40, 0)), ((120, 120), (-80, -40), (-40, 0)), ((80, 120), (-40, -80), (-40, -40))]
    [(197, 3), (50, 50), (144, 23), (249, -76)]
    ((80, 80), (-40, -40), (-40, -40)) ((120, 120), (-40, -40), (0, 0)) (-1, 1) (2, -1) = true := by
  unfold P054 Ib054; rw [layer_eq]; decide +kernel

/-- The slide of face pyramid 54 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem slide_blocked_p054 : db054 = zvNeg da054 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da054) '' interior (hull P054) ∩ interior (hull Ia054)).Nonempty ∧
    ((fun x => x + s • evV db054) '' interior (hull P054) ∩ interior (hull Ib054)).Nonempty :=
  ⟨by decide +kernel, fun s h0 h1 => ⟨slide_overlap_of_chk chka054 s h0 h1, slide_overlap_of_chk chkb054 s h0 h1⟩⟩

/-! trio (84, 85, 86): face pyramid 84 -/
/-- The face pyramid 84. -/
def P084 : List ZV := (layer.getD 84 []).headD []
/-- The slide of pyramid 84, forward, and the icosahedron (body 99) that it enters. -/
def da084 : ZV := ((-13, -21), (13, 21), (0, 0))
def Ia084 : List ZV := (layer.getD 99 []).headD []
theorem chka084 : chkSlide P084 Ia084 da084 ((120, 120), (-80, -40), (-40, 0)) ((76480, 71360), (-34480, -29360), (-13600, -13600))
    ((84800, 84800), (-42800, -42800), (-13600, -13600)) (640, 0) P084 [(100, 0), (230, 0), (220, 0), (90, 0)]
    [((120, 80), (-40, -40), (0, -40)), ((120, 120), (0, -40), (-40, 0)), ((120, 120), (-80, -40), (-40, 0)), ((160, 120), (-40, -80), (-40, -40))]
    [(324, -82), (145, -51), (261, 27), (-90, 106)]
    ((120, 120), (-40, -40), (0, 0)) ((120, 120), (-80, -80), (-40, -40)) (-1, 1) (2, -1) = true := by
  unfold P084 Ia084; rw [layer_eq]; decide +kernel
/-- The slide of pyramid 84, backward, and the icosahedron (body 117) that it enters. -/
def db084 : ZV := ((13, 21), (-13, -21), (0, 0))
def Ib084 : List ZV := (layer.getD 117 []).headD []
theorem chkb084 : chkSlide P084 Ib084 db084 ((160, 120), (-80, -80), (0, -40)) ((92320, 97440), (-51920, -57040), (-14800, -14800))
    ((84000, 84000), (-43600, -43600), (-14800, -14800)) (640, 0) P084 [(90, 0), (270, 0), (200, 0), (80, 0)]
    [((160, 120), (-80, -80), (0, -40)), ((160, 160), (-40, -80), (-40, 0)), ((160, 160), (-120, -80), (-40, 0)), ((120, 160), (-80, -120), (-40, -40))]
    [(197, 3), (50, 50), (144, 23), (249, -76)]
    ((120, 120), (-80, -80), (-40, -40)) ((160, 160), (-80, -80), (0, 0)) (-1, 1) (2, -1) = true := by
  unfold P084 Ib084; rw [layer_eq]; decide +kernel

/-- The slide of face pyramid 84 that keeps its face contacts tight is blocked in both directions: moved by any part of
it, the pyramid overlaps an icosahedron in its interior. -/
theorem slide_blocked_p084 : db084 = zvNeg da084 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da084) '' interior (hull P084) ∩ interior (hull Ia084)).Nonempty ∧
    ((fun x => x + s • evV db084) '' interior (hull P084) ∩ interior (hull Ib084)).Nonempty :=
  ⟨by decide +kernel, fun s h0 h1 => ⟨slide_overlap_of_chk chka084 s h0 h1, slide_overlap_of_chk chkb084 s h0 h1⟩⟩

/-- Face pyramid 13: the slide is blocked in both directions. -/
theorem trio_slide_blocked : ∀ s : ℝ, 0 < s → s ≤ 1 →
    ((fun x => x + s • evV da013) '' interior (hull P013) ∩ interior (hull Ia013)).Nonempty ∧
    ((fun x => x + s • evV db013) '' interior (hull P013) ∩ interior (hull Ib013)).Nonempty := slide_blocked_p013.2

end Rec066.Admiral
