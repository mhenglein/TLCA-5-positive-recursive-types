import Problem5.Work.Q115BucketProof
import Problem5.Work.Q115FourteenTest

namespace Problem5.Work.Q115CoverageC
open Q115BucketProof
open Q115FourteenTest (fallback)

set_option Elab.async false
set_option maxRecDepth 240000
set_option maxHeartbeats 4000000000

certify_shape_row row0 using fallback at 0
certify_shape_row row3 using fallback at 3
certify_shape_row row7 using fallback at 7
certify_shape_row row8 using fallback at 8
certify_shape_row row9 using fallback at 9
certify_shape_row row10 using fallback at 10
certify_shape_row row11 using fallback at 11

end Problem5.Work.Q115CoverageC
