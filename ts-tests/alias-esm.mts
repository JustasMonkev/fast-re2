import RE2, { RE2 as Named } from 're2';

const re: RE2 = new RE2('a');
export const matched: boolean = re.test('a') && new Named('a').test('a');
