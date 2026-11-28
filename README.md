# IB Quest

My IB study tracker: every topic from my study sheet, side by side with its own question set. Each question has a mark-by-mark markscheme, and results sync back into my Google Sheet.

- `index.html`, `app.js`: the app (static, no build step)
- `bank.json`: topics (matched to my study sheet rows) and questions

Hosted with GitHub Pages. The sync key and Apps Script code are **not** in this repo; they live in the sheet's Apps Script and in the app's Settings page.

Past papers: the app reads IB PDFs that the user loads on their own device (stored in the browser's IndexedDB, never uploaded). No IB material is stored in this repo; `bank.json` only holds paper references, page numbers and topic tags. PDF rendering uses PDF.js (Apache-2.0, see `vendor/PDFJS-LICENSE`).
